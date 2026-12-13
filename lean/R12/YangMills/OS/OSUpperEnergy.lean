import YangMills.OS.OSStone

/-!
# An upper energy bound forces a lower one-step bound

The contrapositive detects unbounded energy from a sequence of small
one-step matrix elements. Differentiation is only used at positive time.
-/

namespace YangMills.OS
open scoped InnerProductSpace

variable {A : Type*} [AddCommGroup A] [Module ℂ A] (D : OSData A)

/-- If every domain vector has Rayleigh quotient at most C, the transfer at
time one is bounded below by exp(-C) in quadratic form. -/
theorem osTransfer_lower_of_energy_upper (C : ℝ)
    (hu : ∀ v : osHamDomain D, (⟪v.val,osHam D v⟫_ℂ).re ≤ C * ‖v.val‖ ^ 2)
    (v : OSHilbert D.B) :
    ‖v‖ ^ 2 ≤ Real.exp C * (⟪v, osTransfer D 1 v⟫_ℂ).re := by
  let u (t : ℝ) := osTransfer D t.toNNReal v
  let f (t : ℝ) := Real.exp (2*C*t) * (⟪u t, u t⟫_ℂ).re
  have hc : Continuous u := (osTransfer_strong_continuous D v).comp continuous_real_toNNReal
  have hd (t : ℝ) (ht : 0 < t) : ∃ r, HasDerivAt f r t ∧ 0 ≤ r := by
    let x : osHamDomain D := ⟨u t, osTransfer_mem_osHamDomain D v ht⟩
    have h : HasDerivAt u (-osHam D x) t := by
      dsimp only [x, u]
      rw [osHam_osTransfer D v ht, neg_neg]
      exact osTransfer_hasDerivAt D _ ht
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.inner ℂ h)
    have he := ((hasDerivAt_id' t).const_mul (2*C)).exp
    refine ⟨_, he.mul h', ?_⟩
    change 0 ≤ Real.exp (2*C*t) * (2*C*1) * (⟪x.val,x.val⟫_ℂ).re +
      Real.exp (2*C*t) * (⟪x.val,-osHam D x⟫_ℂ + ⟪-osHam D x,x.val⟫_ℂ).re
    rw [inner_neg_right, inner_neg_left, ← osHam_symm D x x, Complex.add_re,
      Complex.neg_re, re_inner_self_C]
    nlinarith only [mul_le_mul_of_nonneg_left (hu x) (Real.exp_pos (2*C*t)).le]
  have hmono : MonotoneOn f (Set.Icc 0 (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (show Continuous f by unfold f; fun_prop).continuousOn
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,hr,_⟩ := hd t ht.1
      exact hr.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,hr,hp⟩ := hd t ht.1
      exact hr.deriv.symm ▸ hp
  have h := hmono (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num)
  have he : (1/2 : ℝ).toNNReal = 1/2 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  rw [inner_osTransfer_self]
  simpa only [f, u, mul_zero, Real.exp_zero, one_mul, Real.toNNReal_zero,
    osTransfer_zero, ContinuousLinearMap.one_apply, re_inner_self_C, he,
    show 2*C*(1/2) = C by ring] using h

/-- The closed graph theorem excludes an everywhere-defined Hamiltonian
when the Rayleigh quotients are unbounded. -/
theorem osHamDomain_ne_top_of_unbounded
    (hu : ∀ C : ℝ, ∃ v : osHamDomain D, C * ‖v.val‖ ^ 2 < (⟪v.val,osHam D v⟫_ℂ).re) :
    osHamDomain D ≠ ⊤ := by
  intro h
  let i : OSHilbert D.B →ₗ[ℂ] osHamDomain D :=
    LinearMap.id.codRestrict _ (fun x => by rw [h]; trivial)
  let L := (osHam D).comp i
  have he : L.graph = (osHamiltonian D).graph := by
    ext p
    rw [LinearMap.mem_graph_iff]
    have hm : (p.1,L p.1) ∈ (osHamiltonian D).graph := (osHamiltonian D).mem_graph (i p.1)
    exact ⟨fun hp => by rw [← hp] at hm; exact hm,
      fun hp => (osHamiltonian D).mem_graph_snd_inj hp hm rfl⟩
  have hg : IsClosed (L.graph : Set (OSHilbert D.B × OSHilbert D.B)) := by
    rw [he]
    exact osHamiltonian_isClosed D
  let T : OSHilbert D.B →L[ℂ] OSHilbert D.B := ⟨L, L.continuous_of_isClosed_graph hg⟩
  obtain ⟨v,hv⟩ := hu ‖T‖
  apply hv.not_ge
  calc
    _ ≤ ‖v.val‖ * ‖T v.val‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    _ ≤ ‖v.val‖ * (‖T‖ * ‖v.val‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

theorem os_infinite_of_proper_domain (h : osHamDomain D ≠ ⊤) :
    ¬ FiniteDimensional ℂ (OSHilbert D.B) := by
  intro hf
  apply h
  rw [← SetLike.coe_set_eq, Submodule.top_coe, ← (osHamDomain_dense D).closure_eq]
  exact (osHamDomain D).closed_of_finiteDimensional.closure_eq.symm

end YangMills.OS
