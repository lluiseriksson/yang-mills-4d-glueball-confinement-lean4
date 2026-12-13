import YangMills.OS.OSHilbertSpace

/-!
# Uniqueness of the complex completion of a reflected kernel

The domain of the comparison unitary below is literally the completion
of the quotient of complex finitely supported combinations by the null
space of their Schwinger form. No positive definiteness is required.
-/

noncomputable section
namespace YangMills.OS.SchwingerPosData
open scoped InnerProductSpace
variable {X H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem combination_inner (j : X → H) (c d : X →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ j c,Finsupp.linearCombination ℂ j d⟫_ℂ =
      c.sum fun x a => d.sum fun y b => starRingEnd ℂ a * ⟪j x,j y⟫_ℂ * b := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum]
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Identify a realization from its two-point function and totality. -/
theorem completion (B : X → X → ℂ) (j : X → H) (he : ∀ x y, ⟪j x,j y⟫_ℂ = B x y)
    (hd : Dense (Submodule.span ℂ (Set.range j) : Set H)) :
    ∃ S : SchwingerPosData X, S.K = B ∧
      ∃ U : S.Hilbert ≃ₗᵢ[ℂ] H, ∀ x, U (S.vec x) = j x := by
  let L := Finsupp.linearCombination ℂ j
  have h (c d : X →₀ ℂ) : ⟪L c,L d⟫_ℂ =
      c.sum fun x a => d.sum fun y b => starRingEnd ℂ a * B x y * b := by
    simp only [L,combination_inner,he]
  let S : SchwingerPosData X :=
    { K := B
      herm := fun x y => by rw [← he,← he,inner_conj_symm]
      psd := fun c => by rw [← h]; exact inner_self_nonneg (𝕜 := ℂ) (x := L c) }
  let e := osEmbed S.toForm
  have hn (c) : ‖L c‖ = ‖e c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),h]
    exact congrArg Complex.re (osEmbed_inner S.toForm c c).symm
  let F := L.extendOfNorm e
  have hf (c) : F (e c) = L c := LinearMap.extendOfNorm_eq (f := L)
    (osEmbed_denseRange S.toForm) ⟨1,fun c => (hn c).le.trans_eq (one_mul _).symm⟩ c
  let V : S.Hilbert →ₗᵢ[ℂ] H :=
    { toLinearMap := F.toLinearMap
      norm_map' := fun v => by
        change ‖F v‖ = ‖v‖
        refine (osEmbed_denseRange S.toForm).induction_on v (isClosed_eq (by fun_prop) continuous_norm) ?_
        exact fun c => (congrArg norm (hf c)).trans (hn c) }
  have hv (x) : V (S.vec x) = j x := by
    refine (hf (Finsupp.single x 1)).trans ?_
    simp [L]
  have hs : Function.Surjective V := by
    have hr : Submodule.span ℂ (Set.range j) ≤ LinearMap.range V.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact ⟨_,hv x⟩
    exact fun y => V.isometry.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr hr (hd y)
  exact ⟨S,rfl,LinearIsometryEquiv.ofSurjective V hs,hv⟩

end YangMills.OS.SchwingerPosData
