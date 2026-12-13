import YangMills.OS.WilsonSquarePath

/-!
# A spatial plaquette with strictly positive connected correlation

The normalized real trace is a nonconstant physical observable. Strict
positivity of the transfer makes its connected correlation positive at
every finite time separation, including zero.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory Slice
open scoped RealInnerProductSpace

namespace VacuumTransfer
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H} (ht : VacuumTransfer T Ω)
include ht

theorem strict_powers (hp : ∀ v, v ≠ 0 → 0 < ⟪v,T v⟫) (n : ℕ) :
    ∀ v, v ≠ 0 → 0 < ⟪v,(T ^ n) v⟫ := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro v hv
    rw [pow_zero, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hv) _
  | one => simpa only [pow_one] using hp
  | more n ih _ =>
    intro v hv
    have hne : T v ≠ 0 := by
      intro he
      have h := hp v hv
      rw [he, inner_zero_right] at h
      exact lt_irrefl _ h
    rw [pow_succ_apply, pow_succ_apply', ← ht.symm]
    exact ih _ hne

theorem connCorr_pos (hp : ∀ v, v ≠ 0 → 0 < ⟪v,T v⟫) (v : H)
    (hv : ∀ c : ℝ, v ≠ c • Ω) (n : ℕ) : 0 < connCorr T Ω v n := by
  have h := ht.strict_powers hp n _ (sub_ne_zero.mpr (hv ⟪Ω,v⟫))
  rw [map_sub, map_smul, ht.pow_fix, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    ht.inner_vacuum_self, ← ht.pow_symm n Ω v, ht.pow_fix, real_inner_comm Ω v] at h
  unfold connCorr
  nlinarith only [h]

end VacuumTransfer

namespace WilsonSlab.Cube
open scoped WilsonCylinder
variable {k : ℕ} [NeZero k] {β : ℝ}

def plaquette (k : ℕ) [NeZero k] : invariant k :=
  ⟨faceLog k 1, by
    intro a x
    have h := Real.exp_injective (dressing_invariant k 2 a x)
    norm_num at h
    exact h⟩

theorem plaquette_apply (x : SliceLinks k) :
    (plaquette k).val x = traceProbe k (WilsonSquare.holonomy x) := one_mul _

theorem plaquette_fluctuates (hk : 2 ≤ k) (hb : 0 ≤ β) (c : ℝ) :
    observable hb (plaquette k) ≠ c • vacuum k hb := by
  intro he
  let G := ground k hb
  have eq : inc (μ k) (insert hb (plaquette k)).val = inc (μ k) (c • G.ψ.val) := by
    rw [map_smul]
    exact congrArg Subtype.val he
  have hh := ContinuousMap.toLp_injective (μ k) (𝕜 := ℝ) eq
  have hc (x : SliceLinks k) : (plaquette k).val x = c := by
    apply mul_left_cancel₀ (G.pos x).ne'
    rw [mul_comm _ c]
    exact congrArg (fun f : C(SliceLinks k, ℝ) => f x) hh
  have hd (x : SliceLinks k) : dressing k 2 x = Real.exp c := by
    change Real.exp (faceLog k (2/2) x) = _
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0)]
    exact congrArg Real.exp (hc x)
  obtain ⟨x,y,hne⟩ := dressing_varies hk (by norm_num : (0 : ℝ) < 2)
  exact hne ((hd x).trans (hd y).symm)

def plaquetteCov (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) : ℝ :=
  (∫ p, (plaquette k).val p.1 * (plaquette k).val (last n p) ∂pathGibbs k hb n) -
    (∫ p, (plaquette k).val p.1 ∂pathGibbs k hb n) *
      (∫ p, (plaquette k).val (last n p) ∂pathGibbs k hb n)

theorem sun_square_plaquette_decay (hk : 2 ≤ k) (hb : 0 < β) (n : ℕ) :
    0 < plaquetteCov k hb.le n ∧ plaquetteCov k hb.le n ≤ (1 - Real.exp (-8*β))^n := by
  let f := plaquette k
  let G := ground k hb.le
  constructor
  · unfold plaquetteCov
    rw [sun_square_gibbs_pair, (square_marginals hb.le n f).1, (square_marginals hb.le n f).2, ← sq]
    exact G.vacuum_transfer.connCorr_pos (sun_square_strict_positive k hb) _
      (plaquette_fluctuates hk hb.le) n
  · have hn : ‖observable hb.le f‖^2 ≤ 1 := by
      have hu := G.vacuum_transfer.inner_vacuum_self
      unfold Ground.vacuum at hu
      erw [state_inner] at hu
      erw [← real_inner_self_eq_norm_sq, observable, state_inner, ← hu]
      refine integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop)) ?_
      intro x
      have h : f.val x * f.val x ≤ 1 := by
        rw [← sq, ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (by rw [show f = plaquette k from rfl, plaquette_apply]
                                             exact traceProbe_bound _)
      change G.ψ.val x * f.val x * (G.ψ.val x * f.val x) ≤ G.ψ.val x * G.ψ.val x
      rw [mul_mul_mul_comm]
      exact mul_le_of_le_one_right (mul_self_nonneg _) h
    have hr : 0 ≤ 1 - Real.exp (-8*β) := by rw [sub_nonneg, Real.exp_le_one_iff]; linarith
    exact (le_abs_self _).trans ((sun_square_gibbs_decay hb.le n f).trans
      (mul_le_of_le_one_left (pow_nonneg hr _) hn))

end WilsonSlab.Cube
end YangMills.OS
