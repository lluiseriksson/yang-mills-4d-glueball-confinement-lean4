import YangMills.OS.WilsonSpecification

/-!
# Haar resampling after removing the interactions that meet a region

For the forward implication remove the interactions from an arbitrary
law. In the reverse direction check the one-site changes of variables
directly in the prescribed-boundary Gibbs probability.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}
  {R : Finset Point}

def LawOn (β : ℝ) (μ : ProbabilityMeasure (Config k)) (R : Finset Point) : Prop :=
  ∀ z ∈ R, LawAt β μ z

theorem gibbs_lawOn (R : Finset Point) (β : ℝ) (w : Config k) : LawOn β (gibbs R β w) R := by
  intro z hz b F hf
  let B := touching R \ roots z
  let D (v : Config k) := Real.exp (β * energy B v)
  have he (v : Config k) : D (pin z b * v) = D v := by
    have e : energy B (pin z b * v) = energy B v := by
      refine sum_congr rfl fun a ha => action_local a fun x hx => ?_
      have hn : x ≠ z := by
        rintro rfl
        exact (mem_sdiff.mp ha).2 (mem_roots.mpr hx)
      simp [read_mul,read_pin,hn]
    unfold D
    rw [e]
  have hw (v : Config k) (c : ℝ) :
      boltzmann R β v * (Real.exp (-(β * energy (roots z) v)) * c) = D v * c := by
    have e : energy B v + energy (roots z) v = energy (touching R) v :=
      sum_sdiff (roots_subset R hz)
    unfold boltzmann D
    rw [← mul_assoc,← Real.exp_add,← e,mul_add,add_neg_cancel_right]
  let a : Interior R k := fun x => read (pin z b) x
  have ha (u : Interior R k) : fill R w (a * u) = pin z b * fill R w u := by
    apply read_ext
    intro x
    by_cases h : x ∈ R
    · simp [read_mul,read_fill,h,a]
    · have hne : x ≠ z := fun e => h (e.symm ▸ hz)
      simp [read_mul,read_fill,h,read_pin,hne]
  change resample R β (fun v => Real.exp (-(β * energy (roots z) v)) * F (pin z b * v)) w =
    resample R β (fun v => Real.exp (-(β * energy (roots z) v)) * F v) w
  rw [resample_eq R β w (by fun_prop),resample_eq R β w (by fun_prop)]
  simp only [hw]
  rw [← integral_mul_left_eq_self (fun u => D (fill R w u) * F (fill R w u)) a]
  simp only [ha,he]

/-- Divide out the touching Wilson factors, then normalize. -/
def stripped (β : ℝ) (μ : ProbabilityMeasure (Config k)) (R : Finset Point) : Measure (Config k) :=
  (μ : Measure _).tilted (fun w => -(β * energy (touching R) w))

instance stripped_probability (β : ℝ) (μ : ProbabilityMeasure (Config k)) (R : Finset Point) :
    IsProbabilityMeasure (stripped β μ R) :=
  isProbabilityMeasure_tilted (test_integrable (by fun_prop))

theorem stripped_integral (β : ℝ) (μ : ProbabilityMeasure (Config k)) (R : Finset Point)
    (F : Config k → ℝ) :
    (∫ w, F w ∂stripped β μ R) =
      expect μ (fun w => bare β (touching R) w * F w) / expect μ (bare β (touching R)) := by
  rw [stripped,integral_tilted]
  simp only [TwoSided.expect,bare,smul_eq_mul,div_mul_eq_mul_div,integral_div]

theorem LawOn.turn_region (h : LawOn β μ R) (v : Config k)
    {F : Config k → ℝ} (hf : Continuous F) {S : Finset Point} (hs : S ⊆ R) :
    (∫ w, F (mix S (1,v) * w) ∂stripped β μ R) = ∫ w, F w ∂stripped β μ R := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have e : mix ∅ (1,v) = 1 := by apply read_ext; intro x; simp [read_mix]
    simp only [e,one_mul]
  | @insert z S hz ih =>
    have e : mix (Insert.insert z S) (1,v) = pin z (read v z) * mix S (1,v) := by
      apply read_ext
      intro x
      by_cases hx : x = z <;> simp [hx,hz,read_mix,read_mul,read_pin]
      rfl
    rw [e]
    simp only [mul_assoc]
    have H := ih
      (F := fun w => F (pin z (read v z) * w)) (by fun_prop) (fun x hx => hs (mem_insert_of_mem hx))
    rw [H,stripped_integral,stripped_integral]
    have hm := hs (mem_insert_self z S)
    rw [(h z hm).remove (roots_subset R hm) _ F hf]

/-- The stripped law is unchanged by replacing the interior with an
independent sample from product Haar measure. This is measure equality. -/
theorem LawOn.haar_map (h : LawOn β μ R) :
    ((stripped β μ R).prod (interiorHaar R k)).map
      (fun p => fill R p.1 p.2) = stripped β μ R := by
  have hc : Continuous (fun p : Config k × Interior R k => fill R p.1 p.2) := by fun_prop
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have ht (u : Interior R k) := h.turn_region (fill R 1 u) F.continuous (Subset.refl R)
  have he (w : Config k) (u : Interior R k) :
      mix R (1,fill R 1 u) * w = fill R w (u * fun z : ↥R => read w z) := by
    apply read_ext
    intro z
    by_cases hz : z ∈ R <;> simp [read_mul,read_mix,read_fill,hz]
    rfl
  have hv := swap_average (interiorHaar R k) (stripped β μ R)
    (fun u w => F (mix R (1,fill R 1 u) * w)) (by fun_prop)
  have hi (w : Config k) :
      (∫ u, F (mix R (1,fill R 1 u) * w) ∂interiorHaar R k) =
        ∫ u, F (fill R w u) ∂interiorHaar R k := by
    simp_rw [he]
    exact integral_mul_right_eq_self (fun u => F (fill R w u)) _
  simp only [ht,hi,integral_const,probReal_univ,one_smul] at hv
  rw [integral_map hc.measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_prod _ (test_integrable (by fun_prop))]
  exact hv.symm

end YangMills.OS.SpatialGraph.Thermo
