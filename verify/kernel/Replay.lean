import Lean.Util.CollectAxioms
import Lean
import LeanChecker.Replay

/- Adapted from the Wilson area law review package, see LICENSE here.
   Read the actual project closure with private bodies. Replay its constants
   against a fresh Mathlib environment, with no imported project modules. -/
open Lean

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected a signature file"
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let roots := lines.filterMap fun l =>
    if l.startsWith "import " then some (l.drop 7).toString.toName else none
  initSearchPath (← findSysroot)
  let env ← importModules (roots.toArray.map fun n => {module := n}) {}
  let mut names : Array Name := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut mods := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`YangMills).isPrefixOf m then
      mods := mods.push m.toString
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n | throw <| IO.userError s!"unresolved {n}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {n}"
        names := names.push n
        constants := constants.insert n ci
  let mut required := 0
  let mut used : Array String := #[]
  for l in lines do
    if l.startsWith "#check " then
      let n := (l.drop 7).toString.toName
      let some (.thmInfo info) := constants[n]? | throw <| IO.userError s!"expected theorem {n}"
      for c in info.type.getUsedConstants do
        if (`YangMills).isPrefixOf c && !used.contains c.toString then
          used := used.push c.toString
      required := required + 1
  let axioms := (((names.forM CollectAxioms.collect).run env).run {}).2.axioms
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.size == 3 && allowed.all (axioms.contains ·) do
    throw <| IO.userError s!"unexpected dependencies {axioms}"
  IO.println s!"Lean {Lean.versionString} {roots}"
  IO.println s!"{required} required theorems, {mods.size} modules, {names.size} declaration entries"
  IO.println "axioms: propext, Classical.choice, Quot.sound"
  (← IO.getStdout).flush
  let base ← importModules #[{module := `Mathlib}] {}
  if base.header.moduleNames.any ((`YangMills).isPrefixOf ·) then
    throw <| IO.userError "project imports in base"
  let result ← base.replay' constants
  let mut skips := #[]
  for (n, ci) in constants do
    if ci.isUnsafe || ci.isPartial then
      skips := skips.push n.toString
    else unless (result.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"missing after replay {n}"
  IO.println s!"kernel replay: {constants.size} distinct constants, {skips.size} unsafe/partial skipped"
  for m in mods.qsort (· < ·) do IO.println s!"module {m}"
  for n in skips.qsort (· < ·) do IO.println s!"skip {n}"
  for c in used.qsort (· < ·) do IO.println s!"type constant {c}"
