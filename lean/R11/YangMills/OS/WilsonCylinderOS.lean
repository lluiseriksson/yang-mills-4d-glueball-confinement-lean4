import YangMills.OS.WilsonCylinderCut
import YangMills.OS.WilsonCylinderLoop

/-!
# Complex reflection positivity and a strictly positive centered Gibbs test

The real transfer represents both components of the complex quadratic form.
This also closes the existing SU(2) cylinder reflected-form interface.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory Slice
open scoped RealInnerProductSpace

/-- Complexification of a real symmetric positive reflection form. -/
theorem complex_cut_of_real {A X : Type} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (l u : A → X)
    (hl : Continuous l) (hu : Continuous u)
    (hs : ∀ f g : C(X, ℝ), (∫ a, f (l a) * g (u a) ∂μ) = ∫ a, g (l a) * f (u a) ∂μ)
    (hp : ∀ f : C(X, ℝ), 0 ≤ ∫ a, f (l a) * f (u a) ∂μ)
    (F : X → ℂ) (hF : Continuous F) :
    ∃ r : ℝ, 0 ≤ r ∧ (∫ a, star (F (u a)) * F (l a) ∂μ) = (r : ℂ) := by
  let f : C(X, ℝ) := ⟨fun x => (F x).re, Complex.continuous_re.comp hF⟩
  let g : C(X, ℝ) := ⟨fun x => (F x).im, Complex.continuous_im.comp hF⟩
  have hi (p q : C(X, ℝ)) : Integrable (fun a => p (l a) * q (u a)) μ :=
    test_integrable (by fun_prop)
  have hc : Continuous (fun a => star (F (u a)) * F (l a)) := by fun_prop
  have ha := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine ⟨_, add_nonneg (hp f) (hp g), ?_⟩
  erw [← integral_re_add_im ha]
  have hr (a : A) : RCLike.re (star (F (u a)) * F (l a)) =
      f (l a) * f (u a) + g (l a) * g (u a) := by
    change (star (F (u a)) * F (l a)).re = _
    simp [f, g, mul_comm]
  have hj (a : A) : RCLike.im (star (F (u a)) * F (l a)) =
      g (l a) * f (u a) - f (l a) * g (u a) := by
    change (star (F (u a)) * F (l a)).im = _
    simp [f, g]
    ring
  simp_rw [hr, hj]
  rw [integral_add (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _), hs g f, sub_self]
  simp

namespace WilsonCylinder
variable {k : ℕ} [NeZero k]

theorem sun_cylinder_complex_positive {β : ℝ} (hb : 0 ≤ β) (F : Links k → ℂ)
    (hF : Continuous F) :
    ∃ r : ℝ, 0 ≤ r ∧ (∫ A, star (F (reflect A).1.1) * F A.1.1 ∂gibbs k β) = (r : ℂ) := by
  refine complex_cut_of_real (gibbs k β) (fun A => A.1.1) (fun A => (reflect A).1.1)
    continuous_fst.fst continuous_fst.snd ?_ (sun_cylinder_reflection_positive hb) F hF
  intro f g
  rw [sun_cylinder_matrix_element, sun_cylinder_matrix_element]
  exact ((sun_cylinder_transfer_gap k hb).1.symm _ _).symm.trans (real_inner_comm _ _)

theorem gibbs_two (β : ℝ) : gibbs 2 β = gibbsMeasure β := by
  have he : exponent (k := 2) β = logDensity β := by
    funext A
    unfold exponent logDensity traceProbe fundamentalObservable
    push_cast
    ring
  rw [gibbs, he]
  rfl

theorem reflectedForm_positive {β : ℝ} (hb : 0 ≤ β) (F : SU2 × SU2 → ℂ)
    (hF : Continuous F) : ∃ r : ℝ, 0 ≤ r ∧ reflectedForm β F F = (r : ℂ) := by
  rw [reflectedForm, ← gibbs_two]
  exact sun_cylinder_complex_positive hb F hF

theorem state_physical (f : C(Links k, ℝ)) (hf : f ∈ physical k) :
    sliceState f = state (linksHaar k) (physical k) ⟨f,hf⟩ := by
  unfold sliceState
  congr 1
  exact Subtype.ext (average_fixed hf)

/-- The normalized geometric reflected form is strictly positive even after
the vacuum is removed. Both means vanish in this same Gibbs probability. -/
theorem sun_cylinder_loop_test (hk : 2 ≤ k) {β : ℝ} (hb : 0 < β) :
    (∫ A, winding k A.1.1 ∂gibbs k β) = 0 ∧
    (∫ A, winding k (reflect A).1.1 ∂gibbs k β) = 0 ∧
    0 < ∫ A, winding k A.1.1 * winding k (reflect A).1.1 ∂gibbs k β := by
  have e : sliceState (winding k) = loopState k := state_physical _ (winding_physical k)
  have o : sliceState (1 : C(Links k, ℝ)) = vacuum k := state_physical _ (one_physical k)
  have ht := (sun_cylinder_transfer_gap k hb.le).1
  have h₁ := sun_cylinder_matrix_element β (winding k) 1
  have h₂ := sun_cylinder_matrix_element β 1 (winding k)
  erw [e, o, ht.fix, real_inner_comm, loop_centered hk] at h₁
  erw [e, o, ← ht.symm, ht.fix, loop_centered hk] at h₂
  rw [sun_cylinder_matrix_element, e]
  exact ⟨by simpa using h₁, by simpa using h₂, loop_propagates hb k⟩

end WilsonCylinder
end YangMills.OS
