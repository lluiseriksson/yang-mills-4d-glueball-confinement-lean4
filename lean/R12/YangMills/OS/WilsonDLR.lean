import YangMills.OS.WilsonInterior
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Dobrushin–Lanford–Ruelle equations for Wilson links

The conditional expectation is with respect to the full outside σ-algebra.
The tests may be arbitrary continuous real functions of the configuration.
The finite-region specification itself requires no smallness condition.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}
  {R S : Finset Point} {F : Config k → ℝ}

theorem stripped_set (β : ℝ) (μ : ProbabilityMeasure (Config k)) (R : Finset Point)
    (F : Config k → ℝ) (s : Set (Config k)) :
    (∫ w in s, boltzmann R β w * F w ∂stripped β μ R) =
      (∫ w in s, F w ∂(μ : Measure _)) / expect μ (bare β (touching R)) := by
  rw [stripped,setIntegral_tilted,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul,div_mul_eq_mul_div,← mul_assoc,boltzmann,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,one_mul,bare,expect]

omit [NeZero k] in
theorem fill_preimage {s : Set (Config k)} (hs : MeasurableSet[outside R k] s) :
    (fun p : Config k × Interior R k => fill R p.1 p.2) ⁻¹' s = s ×ˢ Set.univ := by
  obtain ⟨t,_,rfl⟩ := hs
  ext p
  simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true,fill_fill]

theorem LawOn.setIntegral (h : LawOn β μ R) (hf : Continuous F)
    {s : Set (Config k)} (hs : MeasurableSet[outside R k] s) :
    (∫ w in s, resample R β F w ∂(μ : Measure _)) = ∫ w in s, F w ∂(μ : Measure _) := by
  have hp : 0 < expect μ (bare β (touching R)) :=
    integral_exp_pos (f := fun w => -(β * energy (touching R) w)) (test_integrable (by fun_prop))
  apply (div_left_inj' hp.ne').mp
  rw [← stripped_set,← stripped_set]
  have hc : Continuous (fun p : Config k × Interior R k => fill R p.1 p.2) := by fun_prop
  have e (G : Config k → ℝ) (hg : Continuous G) :
      (∫ w in s, G w ∂stripped β μ R) =
      ∫ w in s, ∫ u, G (fill R w u) ∂interiorHaar R k ∂stripped β μ R := by
    conv => lhs; rw [← h.haar_map]
    rw [setIntegral_map (outside_le R _ hs) hg.aestronglyMeasurable hc.measurable.aemeasurable,
      fill_preimage hs,← Measure.restrict_prod_eq_prod_univ,
      integral_prod _ (test_integrable (by fun_prop))]
  rw [e _ (by fun_prop),e (fun w => boltzmann R β w * F w) (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [resample_fill R β _ hf,integral_mul_const]
  rw [resample_eq R β w hf]
  exact mul_div_cancel₀ _ (partition_pos R β w).ne'

/-- Conditional expectation given all blocks outside the finite set R. -/
theorem LawOn.conditional (h : LawOn β μ R) (hf : Continuous F) :
    resample R β F =ᵐ[(μ : Measure _)] (μ : Measure _)[F | outside R k] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (outside_le R) (test_integrable hf)
    (fun _ _ _ => (test_integrable (continuous_resample R β hf)).integrableOn)
    (fun _ hs _ => h.setIntegral hf hs) (resample_outside R β hf).aestronglyMeasurable

theorem LawOn.invariant (h : LawOn β μ R) (hf : Continuous F) :
    expect μ (resample R β F) = expect μ F := by
  simpa only [setIntegral_univ,expect] using h.setIntegral hf MeasurableSet.univ

/-- Finite-volume DLR for any prescribed exterior, including nested
regions sharing a boundary. -/
theorem gibbs_conditional (h : R ⊆ S) (β : ℝ) (w : Config k) (hf : Continuous F) :
    resample R β F =ᵐ[(gibbs S β w : Measure _)]
      (gibbs S β w : Measure _)[F | outside R k] :=
  LawOn.conditional (fun z hz => gibbs_lawOn S β w z (h hz)) hf

theorem resample_tower (h : R ⊆ S) (β : ℝ) (w : Config k) (hf : Continuous F) :
    resample S β (resample R β F) w = resample S β F w :=
  LawOn.invariant (μ := gibbs S β w) (R := R) (fun z hz => gibbs_lawOn S β w z (h hz)) hf

/-- All finite-region conditional equations. -/
def DLR (β : ℝ) (μ : ProbabilityMeasure (Config k)) : Prop :=
  ∀ (R : Finset Point) (F : Config k → ℝ), Continuous F →
    resample R β F =ᵐ[(μ : Measure _)] (μ : Measure _)[F | outside R k]

theorem LocalLaw.dlr (h : LocalLaw β μ) : DLR β μ :=
  fun R _ hf => LawOn.conditional (R := R) (fun z _ => h z) hf

theorem DLR.invariant (h : DLR β μ) (R : Finset Point) (hf : Continuous F) :
    expect μ (resample R β F) = expect μ F :=
  (integral_congr_ae (h R F hf)).trans (integral_condExp (outside_le R))

theorem DLR.localLaw (h : DLR β μ) : LocalLaw β μ := by
  intro z b F hf
  let G (w : Config k) := bare β (roots z) w * F (pin z b * w)
  let H (w : Config k) := bare β (roots z) w * F w
  have e : resample {z} β G = resample {z} β H := by
    funext w
    exact gibbs_lawOn {z} β w z (by simp) b F hf
  change expect μ G = expect μ H
  rw [← h.invariant {z} (F := G) (by unfold G; fun_prop),e,
    h.invariant {z} (F := H) (by unfold H; fun_prop)]

theorem dlr_iff_localLaw : DLR β μ ↔ LocalLaw β μ :=
  ⟨DLR.localLaw,LocalLaw.dlr⟩

end YangMills.OS.SpatialGraph.Thermo
