import YangMills.OS.WilsonOSPair

/-!
# An explicit excitation of the physical OS space

Subtract the vacuum component of the unit spatial plaquette. Its transfer
coefficients are strictly positive at every finite integer time. Spatial
and temporal translations together obey the coupling-dependent estimate.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def physicalSquare (k : ℕ) [NeZero k] : physical k :=
  ⟨probe k,loop_physical (f := ⟨traceProbe k,traceProbe_continuous k⟩) (by
    intro a g
    change traceProbe k (a*g*a⁻¹) = traceProbe k g
    rw [traceProbe_cyclic,inv_mul_cancel_left])⟩

def squareSites : Finset Point := {0,(unitDir 0,0),(unitDir 1,0)}

theorem probe_support : OnSites squareSites (futureTest (probe k)) := by
  intro w v h
  have e (x : Lattice 3) (hx : (x,(0 : ℤ)) ∈ squareSites) (i : Fin 3) :
      w.1 0 (x,i) = v.1 0 (x,i) := congrFun (congrArg Prod.fst (h _ hx)) i
  have h0 := e 0 (by exact Finset.mem_insert_self _ _)
  have h1 := e (unitDir 0) (by simp [squareSites])
  have h2 := e (unitDir 1) (by simp [squareSites])
  change traceProbe k (square (w.1 0)) = traceProbe k (square (v.1 0))
  unfold unitDir at h1 h2
  rw [square,square,h0,h0,h1,h2]

def squarePrefactor (k : ℕ) [NeZero k] (β : ℝ) :=
  2 * ‖pastTest (probe k)‖ * ‖futureTest (probe k)‖ * squareSites.card *
    Real.exp (decayRate β * (radius squareSites + radius squareSites + 1 : ℝ))

namespace Reconstruction

variable (A : Reconstruction μ H) (L : Limit hb φ μ)

local notation "S" => A.system L
local notation "D" => SpatialOSData.toOSData (A.system L)
local notation "K" => OSHilbert (OSData.B D)
local notation "Ω" => osVacuum D
local notation "u" => A.J L (physicalSquare k)

def excitation : K := u - ⟪Ω,u⟫_ℂ • Ω

local notation "v" => A.excitation L

theorem excitation_orth : ⟪Ω,v⟫_ℂ = 0 := by
  rw [excitation,inner_sub_right,inner_smul_right,inner_osVacuum_self,mul_one,sub_self]

theorem excitation_pair (a : Lattice 3) (t : NNReal) :
    ⟪v,(S).euclidean (a,t) v⟫_ℂ =
      ⟪u,(S).euclidean (a,t) u⟫_ℂ - ⟪u,Ω⟫_ℂ * ⟪Ω,u⟫_ℂ := by
  have he : ⟪Ω,(S).euclidean (a,t) v⟫_ℂ = 0 := by
    change ⟪Ω,(S).V a (osTransfer D t v)⟫_ℂ = 0
    rw [(S).vacuum_component,inner_osVacuum_osTransfer,A.excitation_orth]
  calc
    _ = ⟪u,(S).euclidean (a,t) v⟫_ℂ := by
      conv_lhs => lhs; rw [excitation]
      rw [inner_sub_left,inner_smul_left,he,mul_zero,sub_zero]
    _ = _ := by
      simp only [excitation,map_sub,map_smul,(S).euclidean_vac,inner_sub_right,inner_smul_right]
      rw [mul_comm]

theorem excitation_time (n : ℕ) :
    ⟪v,osTransfer D n v⟫_ℂ = (connected μ (probe k) n : ℂ) := by
  have e (x : K) : (S).euclidean (0,n) x = osTransfer D n x := (S).zero _
  rw [← e,A.excitation_pair,e,A.matrix_element,A.vacuum_left,A.vacuum_right,
    connected,Complex.ofReal_sub,Complex.ofReal_pow,sq]
  rfl

theorem excitation_ne : v ≠ 0 := by
  intro hz
  have h := A.excitation_time L 0
  rw [hz,inner_zero_left,eq_comm,Complex.ofReal_eq_zero] at h
  exact L.nontrivial.ne' h

theorem excitation_rate (hw : β ≤ Real.log (393/392) / 4) (a : Lattice 3) (n : ℕ) :
    ‖⟪v,(S).euclidean (a,n) v⟫_ℂ‖ ≤ squarePrefactor k β *
      Real.exp (-(length₁ (a,n) : ℝ) / lengthBound β) := by
  rw [A.excitation_pair]
  exact A.joint_rate L hw (physicalSquare k) (physicalSquare k)
    probe_support probe_support a n

end Reconstruction
end YangMills.OS.SpatialGraph.Thermo
