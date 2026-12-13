import YangMills.OS.WilsonDLRLimit
import YangMills.OS.WilsonDLRKernel
import YangMills.OS.WilsonSpatialRate
import YangMills.OS.WilsonWords

/-!
# Spatial clustering of complex Wilson words in the DLR state

Translation invariance follows from uniqueness. All estimates are in
lattice units in the fixed strong-coupling window.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}
  {S T : Finset Point}

/-- Complex tests, in particular normalized oriented Wilson words. -/
theorem LawOn.conditional_complex (h : LawOn β μ S) (F : C(Config k,ℂ)) :
    (fun w => meanℂ (gibbs S β w) F) =ᵐ[(μ : Measure _)]
      (μ : Measure _)[(F : Config k → ℂ) | outside S k] := by
  exact h.conditional_integrable
    (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem DLR.conditional_complex (h : DLR β μ) (S : Finset Point) (F : C(Config k,ℂ)) :
    (fun w => meanℂ (gibbs S β w) F) =ᵐ[(μ : Measure _)]
      (μ : Measure _)[(F : Config k → ℂ) | outside S k] :=
  LawOn.conditional_complex (S := S) (fun z _ => h.localLaw z) F

theorem DLR.translations (h : DLR β μ) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (z : Point) {F : Config k → ℝ} (hf : Continuous F) :
    expect μ (fun w => F (spacetimeShift z w)) = expect μ F := by
  let ν : ProbabilityMeasure (Config k) :=
    ⟨(μ : Measure _).map (spacetimeShift z),by
      constructor
      rw [Measure.map_apply (continuous_shift z).measurable MeasurableSet.univ,
        Set.preimage_univ,measure_univ]⟩
  have E {G : Config k → ℝ} (hg : Continuous G) :
      expect ν G = expect μ (fun w => G (spacetimeShift z w)) :=
    integral_map (continuous_shift z).measurable.aemeasurable hg.aestronglyMeasurable
  have law : LocalLaw β ν := by
    intro x b G hg
    have e (w : Config k) : energy (roots x) (spacetimeShift z w) = energy (roots (x+z)) w := by
      have es : spacetimeShift x (spacetimeShift z w) = spacetimeShift (x+z) w := by
        apply read_ext
        intro y
        simp only [read_shift,add_assoc]
      rw [← energy_shift,es,energy_shift]
    have p (w : Config k) : pin x b * spacetimeShift z w = spacetimeShift z (pin (x+z) b * w) := by
      apply read_ext
      intro y
      simp only [read_mul,read_shift,read_pin,add_left_inj]
    rw [E (by fun_prop),E (G := fun v => Real.exp (-(β * energy (roots x) v)) * G v) (by fun_prop)]
    simp only [e,p]
    exact h.localLaw (x+z) b (fun w => G (spacetimeShift z w)) (by fun_prop)
  exact (E hf).symm.trans (congrArg (fun ρ => expect ρ F) (law.unique h.localLaw hb hw))

theorem DLR.rate_real (h : DLR β μ) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    {F G : C(Config k,ℝ)} (hs : OnSites S F) (ht : OnSites T G) (z : Point) :
    |covariance μ F G z| ≤
      2 * ‖F‖ * ‖G‖ * S.card * Real.exp (decayRate β * (radius T + radius S + 1 : ℝ)) *
        Real.exp (-(length₁ z : ℝ) / lengthBound β) := by
  have e : expect μ (shifted z G) = expect μ G := h.translations hb hw z G.continuous
  simpa only [e,covariance] using h.localLaw.spatial_rate hb hw hs ht z

def prefactor (β : ℝ) (S T : Finset Point) (F G : C(Config k,ℂ)) :=
  2 * (‖realPart F‖ + ‖imagPart F‖) * (‖realPart G‖ + ‖imagPart G‖) * S.card *
    Real.exp (decayRate β * (radius T + radius S + 1 : ℝ))

theorem DLR.rate_complex (h : DLR β μ) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    {F G : C(Config k,ℂ)} (hs : OnSitesℂ S F) (ht : OnSitesℂ T G) (z : Point) :
    ‖covarianceℂ μ F G z‖ ≤ prefactor β S T F G * Real.exp (-(length₁ z : ℝ) / lengthBound β) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [covarianceℂ_re,covarianceℂ_im]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  refine (add_le_add (add_le_add (h.rate_real hb hw hs.real ht.real z)
    (h.rate_real hb hw hs.imag ht.imag z)) (add_le_add (h.rate_real hb hw hs.real ht.imag z)
    (h.rate_real hb hw hs.imag ht.real z))).trans_eq ?_
  unfold prefactor
  ring

/-- Spatial displacements, no reflection or implicit change of time. -/
theorem DLR.spatial_words (h : DLR β μ) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (p q : List Letter) (a : Lattice 3) :
    ‖covarianceℂ μ (wilsonWord k p) (wilsonWord k q) (a,0)‖ ≤
      prefactor β (footprint p) (footprint q) (wilsonWord k p) (wilsonWord k q) *
        Real.exp (-((∑ i, (a i).natAbs : ℕ) : ℝ) / lengthBound β) := by
  simpa only [length₁,Int.natAbs_zero,add_zero] using
    h.rate_complex hb hw (word_local k p) (word_local k q) (a,0)

end YangMills.OS.SpatialGraph.Thermo
