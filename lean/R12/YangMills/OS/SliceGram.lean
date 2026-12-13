import YangMills.OS.SliceKernel

/-!
# Positivity of an exponential of a Gram kernel

Taylor expansion in the Banach algebra of continuous kernels commutes with
the slice pairing. Each coefficient is nonnegative by a recursion on feature
moments. In particular a nonzero quadratic moment gives strict propagation.
-/

noncomputable section
namespace YangMills.OS.Slice
open MeasureTheory
variable {X I : Type} [TopologicalSpace X] [Fintype I]

def rankOne (f : C(X, ℝ)) : Kernel X :=
  ⟨fun p => f p.1 * f p.2, by fun_prop⟩

def gram (t : ℝ) (φ : I → C(X, ℝ)) : Kernel X := t • ∑ i, rankOne (φ i)

theorem gram_apply (t : ℝ) (φ : I → C(X, ℝ)) (x y : X) :
    gram t φ (x,y) = t * ∑ i, φ i x * φ i y := by
  simp [gram, rankOne]

variable [CompactSpace X]
theorem exp_apply (K : Kernel X) (p : X × X) :
    NormedSpace.exp K p = Real.exp (K p) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ p) (continuous_eval_const p) K

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem pair_rankOne (f g : C(X, ℝ)) (K : Kernel X) :
    pair μ f f (K * rankOne g) = pair μ (f*g) (f*g) K := by
  rw [pair_apply, pair_apply]
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [ContinuousMap.mul_apply, rankOne, ContinuousMap.coe_mk]
  ring

variable {t : ℝ} (φ : I → C(X, ℝ))

theorem pair_succ (t : ℝ) (f : C(X, ℝ)) (n : ℕ) :
    pair μ f f (gram t φ ^ (n+1)) =
      t * ∑ i, pair μ (f * φ i) (f * φ i) (gram t φ ^ n) := by
  rw [pow_succ, show gram t φ = t • ∑ i, rankOne (φ i) from rfl, mul_smul_comm,
    Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
  simp_rw [pair_rankOne]

theorem pair_pow_nonneg (ht : 0 ≤ t) (f : C(X, ℝ)) (n : ℕ) :
    0 ≤ pair μ f f (gram t φ ^ n) := by
  induction n generalizing f with
  | zero => rw [pow_zero, pair_one]; exact mul_self_nonneg _
  | succ n ih =>
    rw [pair_succ]
    exact mul_nonneg ht (Finset.sum_nonneg fun i _ => ih _)

theorem pair_exp_lower (ht : 0 ≤ t) (f : C(X, ℝ)) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * pair μ f f (gram t φ ^ n) ≤
      pair μ f f (NormedSpace.exp (gram t φ)) := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (gram t φ)).map
    (pair μ f f) (pair μ f f).continuous
  simp only [Function.comp_def, map_smul, smul_eq_mul] at hs
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n fun j _ =>
    mul_nonneg (by positivity) (pair_pow_nonneg μ φ ht f j)

theorem pair_exp_nonneg (ht : 0 ≤ t) (f : C(X, ℝ)) :
    0 ≤ pair μ f f (NormedSpace.exp (gram t φ)) :=
  (mul_nonneg (by positivity) (pair_pow_nonneg μ φ ht f 0)).trans
    (pair_exp_lower μ φ ht f 0)

/-- A zero quadratic form at positive coupling forces all two-feature
moments to vanish. -/
theorem moment_two_zero (ht : 0 < t) (f : C(X, ℝ))
    (h : pair μ f f (NormedSpace.exp (gram t φ)) ≤ 0) (i j : I) :
    (∫ x, f x * φ i x * φ j x ∂μ) = 0 := by
  have hn := (pair_exp_lower μ φ ht.le f 2).trans h
  have hz : pair μ f f (gram t φ ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right hn (by positivity)
  have aux (g : C(X, ℝ)) (n : ℕ) (a : I)
      (hg : pair μ g g (gram t φ ^ (n+1)) ≤ 0) :
      pair μ (g * φ a) (g * φ a) (gram t φ ^ n) ≤ 0 := by
    rw [pair_succ] at hg
    exact (Finset.single_le_sum (f := fun b => pair μ (g * φ b) (g * φ b) (gram t φ ^ n))
      (fun b _ => pair_pow_nonneg μ φ ht.le _ _) (Finset.mem_univ a)).trans
      (nonpos_of_mul_nonpos_right hg ht)
  have he := aux _ 0 j (aux f 1 i hz)
  rw [pow_zero, pair_one] at he
  simp only [ContinuousMap.mul_apply] at he
  nlinarith

end YangMills.OS.Slice
