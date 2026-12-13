import YangMills.OS.OSComplexification
import YangMills.OS.OSFractional
import YangMills.OS.TransferGap

/-!
# Real transfer matrices as complex OS systems

Separate the real vacuum line before complexifying the orthogonal complement.
All real input matrix elements at integer times are retained.
-/

noncomputable section
namespace YangMills.OS
open scoped InnerProductSpace

/-- A single real transfer with a unit vacuum and a strict bound away from
one on fluctuations. Strict positivity excludes a null sector at one step. -/
structure RealStep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q : ℝ) where
  T : H →L[ℝ] H
  Ω : H
  vac : VacuumTransfer T Ω
  strict : ∀ x, x ≠ 0 → 0 < ⟪x,T x⟫_ℝ
  bound : ‖projectedTransfer T Ω‖ ≤ q
  rate_pos : 0 < q
  rate_lt : q < 1

namespace RealStep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : ℝ} (R : RealStep H q)

abbrev Perp := ↥(ℝ ∙ R.Ω)ᗮ

theorem perp_orth (v : R.Perp) : ⟪R.Ω,v.val⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

theorem mean_fixed (x : H) : ⟪R.Ω, R.T x⟫_ℝ = ⟪R.Ω,x⟫_ℝ := by
  rw [← R.vac.symm, R.vac.fix]

def fluctuation : R.Perp →L[ℝ] R.Perp :=
  (R.T.comp (ℝ ∙ R.Ω)ᗮ.subtypeL).codRestrict _ (fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((R.mean_fixed x.val).trans (R.perp_orth x)))

theorem fluctuation_inj : Function.Injective R.fluctuation := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have he : R.T x.val = 0 := congrArg Subtype.val hx
  have hp := R.strict x.val (fun h => hn (Subtype.ext h))
  rw [he, inner_zero_right] at hp
  exact lt_irrefl _ hp

theorem fluctuation_pos : R.fluctuation.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y => R.vac.symm x.val y.val, fun x => ?_⟩
  change 0 ≤ ⟪R.T x.val, x.val⟫_ℝ
  rw [real_inner_comm]
  by_cases hx : x.val = 0
  · simp [hx]
  exact (R.strict x.val hx).le

theorem fluctuation_bound (x : R.Perp) : ‖R.fluctuation x‖ ≤ q * ‖x‖ := by
  have h := (projectedTransfer R.T R.Ω).le_opNorm x.val
  rw [projectedTransfer_apply, R.perp_orth, zero_smul, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right R.bound (norm_nonneg _))

def step : GappedStep (ComplexPair R.Perp) q where
  Q := ComplexPair.lift R.fluctuation
  pos := ComplexPair.lift_nonneg R.fluctuation_pos
  inj := ComplexPair.lift_injective R.fluctuation_inj
  bound := (ComplexPair.norm_lift_le R.fluctuation).trans
    (ContinuousLinearMap.opNorm_le_bound _ R.rate_pos.le R.fluctuation_bound)
  rate_pos := R.rate_pos
  rate_lt := R.rate_lt

def centered (x : H) : R.Perp :=
  ⟨x - ⟪R.Ω,x⟫_ℝ • R.Ω, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [inner_sub_right, real_inner_smul_right, R.vac.inner_vacuum_self, mul_one, sub_self])⟩

theorem centered_inner (x y : H) :
    ⟪R.centered x,R.centered y⟫_ℝ = ⟪x,y⟫_ℝ - ⟪R.Ω,x⟫_ℝ * ⟪R.Ω,y⟫_ℝ := by
  change ⟪x - ⟪R.Ω,x⟫_ℝ • R.Ω, (R.centered y).val⟫_ℝ = _
  rw [inner_sub_left, real_inner_smul_left, R.perp_orth, mul_zero, sub_zero]
  change ⟪x,y - ⟪R.Ω,y⟫_ℝ • R.Ω⟫_ℝ = _
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm x R.Ω, mul_comm]

/-- A named type keeps the instances on nested L² submodules small. -/
def Tests := ℂ × ComplexPair R.Perp

instance : AddCommGroup R.Tests := inferInstanceAs (AddCommGroup (ℂ × ComplexPair R.Perp))
instance : Module ℂ R.Tests := inferInstanceAs (Module ℂ (ℂ × ComplexPair R.Perp))

/-- Put a real state into the split complex test space. -/
def test (x : H) : R.Tests := (⟪R.Ω,x⟫_ℝ, ComplexPair.mk (R.centered x) 0)

theorem step_test (x : H) : R.step.Q (R.test x).2 = (R.test (R.T x)).2 := by
  change ComplexPair.mk (R.fluctuation (R.centered x)) (R.fluctuation 0) =
    ComplexPair.mk (R.centered (R.T x)) 0
  rw [map_zero]
  congr 1
  apply Subtype.ext
  change R.T (x - ⟪R.Ω,x⟫_ℝ • R.Ω) = R.T x - ⟪R.Ω,R.T x⟫_ℝ • R.Ω
  rw [map_sub, map_smul, R.vac.fix, R.mean_fixed]

variable [CompleteSpace H]

local instance perpComplete : @CompleteSpace R.Perp
    (inferInstanceAs (NormedAddCommGroup R.Perp)).toUniformSpace :=
  (ℝ ∙ R.Ω).isClosed_orthogonal.completeSpace_coe

abbrev data : OSData R.Tests := R.step.data

theorem clustering : OSExpClustering R.data (-Real.log q) := R.step.clustering

def embed (x : H) : OSHilbert R.data.B := osEmbed R.data.B (R.test x)

theorem embed_inner (x y : H) : ⟪R.embed x, R.embed y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) := by
  rw [embed, embed, osEmbed_inner]
  change (GappedStep.form _).form (R.test x) (R.test y) = _
  simp only [GappedStep.form, test, ComplexPair.inner_eq, ComplexPair.re_mk, ComplexPair.im_mk,
    inner_zero_left, inner_zero_right, add_zero, sub_zero, R.centered_inner, Complex.conj_ofReal]
  apply Complex.ext <;> simp

theorem embed_smul (c : ℝ) (x : H) : R.embed (c • x) = (c : ℂ) • R.embed x := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    R.embed_inner, Complex.ofReal_mul,
    Complex.conj_ofReal]
  ring

theorem embed_vac : R.embed R.Ω = osVacuum R.data := by
  have he : R.centered R.Ω = 0 := Subtype.ext (by
    change R.Ω - ⟪R.Ω,R.Ω⟫_ℝ • R.Ω = 0
    rw [R.vac.inner_vacuum_self, one_smul, sub_self])
  have ht : R.test R.Ω = (1,0) := by
    simp only [test, he, R.vac.inner_vacuum_self, Complex.ofReal_one]
    rfl
  rw [embed, ht]
  rfl

theorem transfer_one (x : H) : osTransfer R.data 1 (R.embed x) = R.embed (R.T x) := by
  rw [embed, embed, osTransfer_embed]
  apply congrArg (osEmbed R.data.B)
  change R.step.shift 1 (R.test x) = R.test (R.T x)
  rw [GappedStep.shift_apply, show R.step.power 1 = R.step.Q by
    simpa using R.step.power_nat 1, R.step_test]
  simp [test, R.mean_fixed]

theorem transfer_nat (n : ℕ) (x : H) :
    osTransfer R.data n (R.embed x) = R.embed ((R.T ^ n) x) := by
  induction n with
  | zero => simp [osTransfer_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, osTransfer_add_apply, ih, R.transfer_one, pow_succ',
      ContinuousLinearMap.mul_apply]

theorem matrix_element (n : ℕ) (x y : H) :
    ⟪R.embed x, osTransfer R.data n (R.embed y)⟫_ℂ = (⟪x,(R.T ^ n) y⟫_ℝ : ℂ) := by
  rw [R.transfer_nat, R.embed_inner]

end RealStep
end YangMills.OS
