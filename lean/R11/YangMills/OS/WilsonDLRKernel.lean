import YangMills.OS.WilsonDLR

/-!
# Wilson resampling as a Markov kernel

The continuous identities determine measures on every exterior event.
Consequently the conditional law works for every integrable test.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory ProbabilityTheory Slice TwoSided
open scoped ENNReal WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}
  {R S : Finset Point}

theorem measurable_gibbs (R : Finset Point) (β : ℝ) :
    Measurable (fun w : Config k => (gibbs R β w : Measure (Config k))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let f (p : Config k × Interior R k) := fill R p.1 p.2
  have hc : Continuous f := by unfold f; fun_prop
  have hp : Continuous (partition R β (k := k)) :=
    continuous_average _ (f := fun w u => boltzmann R β (fill R w u)) (by fun_prop)
  let d (p : Config k × Interior R k) :=
    ENNReal.ofReal (boltzmann R β (f p) / partition R β p.1)
  have hd : Measurable d := ((continuous_boltzmann R β).comp hc |>.measurable.div
    (hp.comp continuous_fst).measurable).ennreal_ofReal
  let g := (f ⁻¹' s).indicator d
  have hg : Measurable g := hd.indicator (hc.measurable hs)
  have e (w : Config k) : (gibbs R β w : Measure (Config k)) s =
      ∫⁻ u, g (w,u) ∂interiorHaar R k := by
    have hm : Measurable (fill R w) := (continuous_fill R continuous_const continuous_id).measurable
    change ((interiorHaar R k).tilted
      (fun u => β * energy (touching R) (fill R w u))).map (fill R w) s = _
    rw [Measure.map_apply hm hs,tilted_apply,← lintegral_indicator (hm hs)]
    apply lintegral_congr
    intro u
    by_cases h : fill R w u ∈ s <;>
      simp [g,d,f,Set.indicator,h,boltzmann,partition]
  simp_rw [e]
  exact hg.lintegral_prod_right'

def specification (k : ℕ) [NeZero k] (R : Finset Point) (β : ℝ) : Kernel (Config k) (Config k) :=
  ⟨fun w => (gibbs R β w : Measure (Config k)),measurable_gibbs R β⟩

instance (k : ℕ) [NeZero k] (R : Finset Point) (β : ℝ) :
    IsMarkovKernel (specification k R β) :=
  ⟨fun w => inferInstanceAs (IsProbabilityMeasure (gibbs R β w : Measure (Config k)))⟩

theorem specification_fill (R : Finset Point) (β : ℝ) (w : Config k) (u : Interior R k) :
    specification k R β (fill R w u) = specification k R β w := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  exact fun F => resample_fill R β w F.continuous u

theorem specification_outside (k : ℕ) [NeZero k] (R : Finset Point) (β : ℝ) :
    Measurable[outside R k] (fun w => specification k R β w) := by
  have hm : Measurable[outside R k] (fun w : Config k => fill R w 1) :=
    Measurable.of_comap_le le_rfl
  have he := (specification k R β).measurable.comp hm
  simpa only [Function.comp_def,specification_fill] using he

/-- Every exterior event keeps its truth value, for every starting field. -/
theorem specification_proper (β : ℝ) (w : Config k) {s : Set (Config k)}
    (hs : MeasurableSet[outside R k] s) :
    specification k R β w s = s.indicator (fun _ => 1) w := by
  let ν := (interiorHaar R k).tilted (fun u => β * energy (touching R) (fill R w u))
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (test_integrable (by fun_prop))
  have hm : Measurable (fill R w) := (continuous_fill R continuous_const continuous_id).measurable
  have he (u : Interior R k) : fill R w u ∈ s ↔ w ∈ s := by
    obtain ⟨t,_,rfl⟩ := hs
    simp only [Set.mem_preimage,fill_fill]
  change ν.map (fill R w) s = _
  rw [Measure.map_apply hm (outside_le R _ hs)]
  by_cases hw : w ∈ s
  · have e : fill R w ⁻¹' s = Set.univ := Set.eq_univ_of_forall fun u => (he u).mpr hw
    rw [e,measure_univ,Set.indicator_of_mem hw]
  · have e : fill R w ⁻¹' s = ∅ := Set.eq_empty_of_forall_notMem fun u hu => hw ((he u).mp hu)
    rw [e,measure_empty,Set.indicator_of_notMem hw]

/-- Kernel invariance after restriction to an arbitrary exterior event. -/
theorem LawOn.specification_restrict (h : LawOn β μ R) {s : Set (Config k)}
    (hs : MeasurableSet[outside R k] s) :
    specification k R β ∘ₘ (μ : Measure _).restrict s = (μ : Measure _).restrict s := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (test_integrable F.continuous),
    Kernel.const_apply]
  exact h.setIntegral F.continuous hs

theorem LawOn.stationary (h : LawOn β μ R) :
    specification k R β ∘ₘ (μ : Measure _) = (μ : Measure _) := by
  simpa only [Measure.restrict_univ] using h.specification_restrict MeasurableSet.univ

theorem specification_tower (k : ℕ) [NeZero k] (h : R ⊆ S) (β : ℝ) :
    specification k R β ∘ₖ specification k S β = specification k S β := by
  apply Kernel.ext
  intro w
  have law : LawOn β (gibbs S β w) R := fun z hz => gibbs_lawOn S β w z (h hz)
  exact law.stationary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Config k → E}

theorem LawOn.conditional_integrable (h : LawOn β μ R) (hf : Integrable F (μ : Measure _)) :
    (fun w => ∫ y, F y ∂specification k R β w) =ᵐ[(μ : Measure _)]
      (μ : Measure _)[F | outside R k] := by
  have hp {s : Set (Config k)} (hs : MeasurableSet[outside R k] s) :
      Integrable F ((specification k R β ∘ₖ Kernel.const Unit ((μ : Measure _).restrict s)) ()) := by
    rw [← Measure.comp_eq_comp_const_apply,h.specification_restrict hs]
    exact hf.restrict
  refine ae_eq_condExp_of_forall_setIntegral_eq (outside_le R) hf
    (fun _ hs _ => (hp hs).integral_comp) ?_ ?_
  · intro s hs _
    have he := Kernel.integral_comp (hp hs)
    rw [Kernel.const_apply,← Measure.comp_eq_comp_const_apply,h.specification_restrict hs] at he
    exact he.symm
  · have hm : Measurable[outside R k] (fun w : Config k => fill R w 1) :=
      Measurable.of_comap_le le_rfl
    have hg := (hf.1.stronglyMeasurable_mk.integral_kernel
      (κ := specification k R β)).comp_measurable hm
    simp only [Function.comp_def,specification_fill] at hg
    refine ⟨_,hg,?_⟩
    have he : F =ᵐ[specification k R β ∘ₘ (μ : Measure _)] hf.1.mk F := by
      rw [h.stationary]
      exact hf.1.ae_eq_mk
    filter_upwards [Measure.ae_ae_of_ae_comp he] with w hw using integral_congr_ae hw

theorem DLR.conditional_integrable (h : DLR β μ) (R : Finset Point)
    (hf : Integrable F (μ : Measure _)) :
    (fun w => ∫ y, F y ∂(gibbs R β w : Measure (Config k))) =ᵐ[(μ : Measure _)]
      (μ : Measure _)[F | outside R k] :=
  LawOn.conditional_integrable (R := R) (fun z _ => h.localLaw z) hf

theorem gibbs_conditional_integrable (h : R ⊆ S) (β : ℝ) (w : Config k)
    (hf : Integrable F (gibbs S β w : Measure (Config k))) :
    (fun v => ∫ y, F y ∂(gibbs R β v : Measure (Config k))) =ᵐ[(gibbs S β w : Measure _)]
      (gibbs S β w : Measure _)[F | outside R k] :=
  LawOn.conditional_integrable (R := R) (μ := gibbs S β w)
    (fun z hz => gibbs_lawOn S β w z (h hz)) hf

end YangMills.OS.SpatialGraph.Thermo
