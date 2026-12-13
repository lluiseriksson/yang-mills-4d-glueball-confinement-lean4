import YangMills.OS.WilsonPeriodicDLR

/-!
# Mixed matrix elements of the physical Wilson transfer

The connected OS coefficient at any spatial displacement and any whole
number of time steps is exactly a DLR covariance with the first test
reflected. In particular the R8 rate applies using the reflected support.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def pastTest (f : Test k) : C(Config k,ℝ) := ⟨fun w => f (past w),by fun_prop⟩
def futureTest (f : Test k) : C(Config k,ℝ) := ⟨fun w => f (future w),by fun_prop⟩

omit [NeZero k] in
theorem future_delay (w : Config k) (n : ℕ) :
    future (move n w) = delay n (future w) := by
  induction n generalizing w with
  | zero => simp [delay,move]
  | succ n ih =>
    have e : move (↑(n+1 : ℕ)) w = move n (move 1 w) := by simp [move,add_assoc]
    rw [e,ih,future_move,delay_succ]

omit [NeZero k] in
theorem shift_delay (a : Lattice 3) (g : Test k) (w : Config k) (n : ℕ) :
    shiftTest a g (delay n (future w)) = g (future (spacetimeShift (a,n) w)) := by
  rw [← future_delay]
  rfl

namespace Reconstruction

variable (A : Reconstruction μ H) (L : Limit hb φ μ)

local notation "S" => A.system L
local notation "Ω" => osVacuum (SpatialOSData.toOSData (A.system L))

theorem joint_pair (f g : physical k) (a : Lattice 3) (n : ℕ) :
    ⟪A.J L f,(S).euclidean (a,n) (A.J L g)⟫_ℂ =
      (expect μ (fun w => pastTest f.val w * futureTest g.val (spacetimeShift (a,n) w)) : ℂ) := by
  change ⟪_,(S).V a (osTransfer (S).toOSData n (A.J L g))⟫_ℂ = _
  rw [← (S).transfer,A.translation,A.matrix_element]
  unfold reflected
  change (expect μ (fun w => f.val (past w) * shiftTest a g.val (delay n (future w))) : ℂ) = _
  simp_rw [shift_delay]
  rfl

theorem vacuum_left (g : physical k) :
    ⟪Ω,A.J L g⟫_ℂ = (expect μ (futureTest g.val) : ℂ) := by
  have h := A.matrix_element L (unitTest k) g 0
  rw [A.vacuum,Nat.cast_zero,osTransfer_zero,ContinuousLinearMap.one_apply] at h
  simpa [reflected,unitTest,delay,futureTest] using h

theorem vacuum_right (f : physical k) :
    ⟪A.J L f,Ω⟫_ℂ = (expect μ (pastTest f.val) : ℂ) := by
  have h := A.matrix_element L f (unitTest k) 0
  rw [A.vacuum,Nat.cast_zero,osTransfer_zero,ContinuousLinearMap.one_apply] at h
  simpa [reflected,unitTest,pastTest] using h

theorem joint_covariance (f g : physical k) (a : Lattice 3) (n : ℕ) :
    ⟪A.J L f,(S).euclidean (a,n) (A.J L g)⟫_ℂ - ⟪A.J L f,Ω⟫_ℂ * ⟪Ω,A.J L g⟫_ℂ =
      (covariance μ (pastTest f.val) (futureTest g.val) (a,n) : ℂ) := by
  rw [A.joint_pair,A.vacuum_left,A.vacuum_right,covariance,Complex.ofReal_sub,Complex.ofReal_mul]

theorem joint_rate (hw : β ≤ Real.log (393/392) / 4) (f g : physical k)
    {P Q : Finset Point} (hp : OnSites P (pastTest f.val)) (hq : OnSites Q (futureTest g.val))
    (a : Lattice 3) (n : ℕ) :
    ‖⟪A.J L f,(S).euclidean (a,n) (A.J L g)⟫_ℂ - ⟪A.J L f,Ω⟫_ℂ * ⟪Ω,A.J L g⟫_ℂ‖ ≤
      2 * ‖pastTest f.val‖ * ‖futureTest g.val‖ * P.card *
        Real.exp (decayRate β * (radius Q + radius P + 1 : ℝ)) *
          Real.exp (-(length₁ (a,n) : ℝ) / lengthBound β) := by
  rw [A.joint_covariance,Complex.norm_real,Real.norm_eq_abs]
  exact L.dlr.rate_real hb hw hp hq _

end Reconstruction
end YangMills.OS.SpatialGraph.Thermo
