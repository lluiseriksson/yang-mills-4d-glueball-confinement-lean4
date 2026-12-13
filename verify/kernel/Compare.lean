import Lean

open Lean
deriving instance BEq for Lean.InductiveVal

/- Compare kernel declaration data. Ignore file layout and editor metadata. -/
def sameDeclaration : ConstantInfo → ConstantInfo → Bool
  | .defnInfo x, .defnInfo y => x == y
  | .thmInfo x, .thmInfo y => x == y
  | .opaqueInfo x, .opaqueInfo y => x == y
  | .inductInfo x, .inductInfo y => x == y
  | .ctorInfo x, .ctorInfo y => x == y
  | .recInfo x, .recInfo y => x == y
  | _, _ => false

def main (args : List String) : IO Unit := do
  let [mod, fresh, cached] := args | throw <| IO.userError "module, new and existing object required"
  let (a, _) ← readModuleData fresh
  let (b, _) ← readModuleData cached
  unless a.imports == b.imports do throw <| IO.userError "imports differ"
  let mut old : Std.HashMap Name ConstantInfo := {}
  for c in b.constants do old := old.insert c.name c
  unless a.constants.size == old.size do throw <| IO.userError "different counts"
  for c in a.constants do
    let some other := old[c.name]? | throw <| IO.userError s!"missing {c.name}"
    unless sameDeclaration c other do throw <| IO.userError s!"changed declaration {c.name}"
    old := old.erase c.name
  unless old.isEmpty do throw <| IO.userError "leftover declarations"
  IO.println s!"{mod} matched imports and {a.constants.size} declarations"
