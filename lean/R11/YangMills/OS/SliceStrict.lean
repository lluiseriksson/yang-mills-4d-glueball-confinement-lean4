import YangMills.OS.SliceGram

/-!
# Strict positivity on the completed space

Every monomial in the features gives a rank-one lower bound. Passing that
inequality to the completion before using Stone-Weierstrass rules out a
null vector anywhere in the Hilbert space.
-/

noncomputable section
namespace YangMills.OS.Slice
open MeasureTheory Topology
open scoped RealInnerProductSpace
variable {X I : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] [Fintype I] (φ : I → C(X, ℝ))
    {t : ℝ}

theorem monomial_lower (ht : 0 < t) (g : C(X, ℝ))
    (hg : g ∈ Submonoid.closure (Set.range φ)) :
    ∃ n : ℕ, ∀ f : C(X, ℝ), t^n * (∫ x, f x * g x ∂μ)^2 ≤
      pair μ f f (gram t φ ^ n) := by
  induction hg using Submonoid.closure_induction_left with
  | one => exact ⟨0,fun f => by simp [pair_one, sq]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1, fun f => ?_⟩
    rw [pair_succ, pow_succ', mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      pair μ (f * φ j) (f * φ j) (gram t φ ^ n))
      (fun j _ => pair_pow_nonneg μ φ ht.le _ _) (Finset.mem_univ i))
    simpa only [ContinuousMap.mul_apply, mul_assoc] using h (f * φ i)

theorem strict_of_gram (ht : 0 < t)
    (hs : (Algebra.adjoin ℝ (Set.range φ)).SeparatesPoints)
    (D : C(X, ℝ)) (hd : ∀ x, 0 < D x)
    {M : Submodule ℝ C(X, ℝ)} (T : Space μ M →L[ℝ] Space μ M)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ f : M, ⟪state μ M f,T (state μ M f)⟫ =
      c * pair μ (f.val * D) (f.val * D) (NormedSpace.exp (gram t φ))) :
    ∀ v, v ≠ 0 → 0 < ⟪v,T v⟫ := by
  intro v hv
  by_contra! hz
  have hm (g : C(X, ℝ)) (hg : g ∈ Submonoid.closure (Set.range φ)) :
      ⟪v.val,inc μ (D*g)⟫ = 0 := by
    obtain ⟨n,hn⟩ := monomial_lower μ φ ht g hg
    have H (w : Space μ M) :
        c * ((n.factorial : ℝ)⁻¹ * (t^n * ⟪w.val,inc μ (D*g)⟫^2)) ≤ ⟪w,T w⟫ := by
      refine (state_dense μ M).induction_on w (isClosed_le (by fun_prop) (by fun_prop)) ?_
      intro f
      rw [he]
      apply mul_le_mul_of_nonneg_left _ hc.le
      refine le_trans ?_ (pair_exp_lower μ φ ht.le _ n)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change t^n * ⟪inc μ f.val,inc μ (D*g)⟫^2 ≤ _
      rw [inner_inc]
      simpa only [ContinuousMap.mul_apply, mul_assoc] using hn (f.val * D)
    by_contra h
    exact (not_lt_of_ge ((H v).trans hz)) (by positivity)
  have hall (g : C(X, ℝ)) : ⟪v.val,inc μ (D*g)⟫ = 0 := by
    have hdens : g ∈ closure (↑(Algebra.adjoin ℝ (Set.range φ)) : Set C(X, ℝ)) := by
      change g ∈ (Algebra.adjoin ℝ (Set.range φ)).topologicalClosure
      rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
      exact Algebra.mem_top
    refine closure_minimal (s := (↑(Algebra.adjoin ℝ (Set.range φ)) : Set C(X, ℝ)))
      (t := {f | ⟪v.val,inc μ (D*f)⟫ = 0}) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hdens
    intro f hf
    change f ∈ (Algebra.adjoin ℝ (Set.range φ)).toSubmodule at hf
    rw [Algebra.adjoin_eq_span] at hf
    change ⟪v.val,inc μ (D*f)⟫ = 0
    induction hf using Submodule.span_induction with
    | mem x hx => exact hm x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add, inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [mul_smul_comm, map_smul, real_inner_smul_right, hx, mul_zero]
  have hzero (w : Space μ M) : ⟪v,w⟫ = 0 := by
    refine (state_dense μ M).induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro f
    let g : C(X, ℝ) := ⟨fun x => f.val x / D x,
      f.val.continuous.div D.continuous (fun x => (hd x).ne')⟩
    have heq : D*g = f.val := by
      ext x
      exact mul_div_cancel₀ _ (hd x).ne'
    have h := hall g
    rw [heq] at h
    exact h
  exact hv (inner_self_eq_zero.mp (hzero v))

end YangMills.OS.Slice
