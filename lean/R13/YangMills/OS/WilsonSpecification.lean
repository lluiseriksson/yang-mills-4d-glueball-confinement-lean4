import YangMills.OS.WilsonReplica
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# A finite Wilson specification with prescribed exterior links

A region is a finite set of sites, each carrying all four outgoing links.
The energy counts each base point whose stencil meets the region once.
Including entire base-point bundles adds some exterior-only terms. They
cancel between numerator and partition function.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

abbrev Interior (R : Finset Point) (k : ℕ) := ↥R → Block k

variable {k : ℕ} (R : Finset Point)

/-- Replace precisely the blocks in R. -/
def fill (w : Config k) (u : Interior R k) : Config k :=
  assemble fun z => if h : z ∈ R then u ⟨z,h⟩ else read w z

theorem read_fill (w : Config k) (u : Interior R k) (z : Point) :
    read (fill R w u) z = if h : z ∈ R then u ⟨z,h⟩ else read w z := rfl

@[fun_prop] theorem continuous_fill {X : Type} [TopologicalSpace X]
    {w : X → Config k} {u : X → Interior R k} (hw : Continuous w) (hu : Continuous u) :
    Continuous (fun x => fill R (w x) (u x)) := by
  apply continuous_assemble.comp
  apply continuous_pi
  intro z
  by_cases h : z ∈ R
  · simp only [dif_pos h]
    exact (continuous_apply _).comp hu
  · simp only [dif_neg h]
    exact (continuous_read z).comp hw

@[simp] theorem fill_fill (w : Config k) (u v : Interior R k) :
    fill R (fill R w u) v = fill R w v := by
  apply read_ext
  intro z
  by_cases h : z ∈ R <;> simp [read_fill,h]

/-- The outside σ-algebra, obtained by clearing the interior blocks. -/
abbrev outside (k : ℕ) : MeasurableSpace (Config k) :=
  MeasurableSpace.comap (fun w : Config k => fill R w 1) inferInstance

theorem outside_le : outside R k ≤ (inferInstance : MeasurableSpace (Config k)) :=
  measurable_iff_comap_le.mp (continuous_fill R continuous_id continuous_const).measurable

def touching := R.biUnion roots

theorem roots_subset {z : Point} (hz : z ∈ R) : roots z ⊆ touching R :=
  fun _ ha => mem_biUnion.mpr ⟨z,hz,ha⟩

variable [NeZero k]

abbrev interiorHaar (k : ℕ) [NeZero k] : Measure (Interior R k) :=
  Measure.pi fun _ => blockHaar k

def boltzmann (β : ℝ) (w : Config k) := Real.exp (β * energy (touching R) w)

@[fun_prop] theorem continuous_boltzmann (β : ℝ) :
    Continuous (boltzmann R β (k := k)) := by unfold boltzmann; fun_prop

variable (β : ℝ) (w : Config k)

def partition := ∫ u, boltzmann R β (fill R w u) ∂interiorHaar R k

theorem partition_pos : 0 < partition R β w :=
  integral_exp_pos (f := fun u => β * energy (touching R) (fill R w u))
    (test_integrable (by fun_prop))

/-- The Gibbs probability on configurations with fixed exterior w. -/
def gibbs : ProbabilityMeasure (Config k) :=
  let ν := (interiorHaar R k).tilted (fun u => β * energy (touching R) (fill R w u))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (test_integrable (by fun_prop))
  ⟨ν.map (fill R w), by
    constructor
    have hc : Continuous (fill R w) := continuous_fill R continuous_const continuous_id
    rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

def resample (F : Config k → ℝ) (v : Config k) := expect (gibbs R β v) F

theorem resample_eq {F : Config k → ℝ} (hf : Continuous F) :
    resample R β F w =
      (∫ u, boltzmann R β (fill R w u) * F (fill R w u) ∂interiorHaar R k) /
        partition R β w := by
  have hc : Continuous (fill R w) := continuous_fill R continuous_const continuous_id
  change (∫ x, F x ∂((interiorHaar R k).tilted
    (fun u => β * energy (touching R) (fill R w u))).map (fill R w)) = _
  rw [integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable,integral_tilted,← integral_div]
  simp only [smul_eq_mul,div_mul_eq_mul_div,boltzmann,partition]

@[fun_prop] theorem continuous_resample {F : Config k → ℝ} (hf : Continuous F) :
    Continuous (resample R β F) := by
  have hc : Continuous (partition R β (k := k)) :=
    continuous_average _ (f := fun v u => boltzmann R β (fill R v u)) (by fun_prop)
  simp_rw [show resample R β F = _ from funext (fun v => resample_eq R β v hf)]
  exact (continuous_average _ (f := fun v u => boltzmann R β (fill R v u) * F (fill R v u))
    (by fun_prop)).div hc (fun v => (partition_pos R β v).ne')

theorem resample_fill {F : Config k → ℝ} (hf : Continuous F) (u : Interior R k) :
    resample R β F (fill R w u) = resample R β F w := by
  simp only [resample_eq R β _ hf,partition,fill_fill]

theorem resample_outside {F : Config k → ℝ} (hf : Continuous F) :
    Measurable[outside R k] (resample R β F) := by
  have hm : Measurable[outside R k] (fun v : Config k => fill R v 1) := Measurable.of_comap_le le_rfl
  have h := (continuous_resample R β hf).measurable.comp hm
  simpa only [Function.comp_def,resample_fill R β _ hf] using h

end YangMills.OS.SpatialGraph.Thermo
