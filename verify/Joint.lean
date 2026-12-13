import YangMills.OS.WilsonGlueballOS
import YangMills.OS.WilsonGlueballEdge
import YangMills.OS.OSVectorLaplace

/- A review corollary at the R13 pin. Both spectra use the same law.
   The final two estimates specialize to SU(3) separately. -/
noncomputable section
namespace Review
open YangMills.OS YangMills.OS.SpatialGraph
open Thermo TwoSided MeasureTheory Filter Topology
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

theorem commonLaw {k : ℕ} [NeZero k] {β : ℝ} (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) :
    ∃ (μ : ProbabilityMeasure (Config k)) (L : Limit hb id μ) (ν : Measure ℝ),
      (∀ η, DLR β η ↔ η = μ) ∧ DLR β μ ∧ Hypercubic μ ∧
      RectangleBounds β μ ∧ TemporalConfinement β μ ∧
      (∀ R, Tendsto (finitePotential μ R) atTop (𝓝 (staticPotential μ R)) ∧
        Tendsto (effectivePotential μ R) atTop (𝓝 (staticPotential μ R)) ∧
        LoopTransfer μ R ∧ ∀ᶠ T in atTop, 0 < creutzRatio μ R T) ∧
      5 ≤ stringTensionBound β ∧ stringTensionBound β ≤ stringTension μ ∧
      stringTension μ ≤ -Real.log (plaquetteMean μ) ∧
      Tendsto (fun p : ℕ × ℕ => areaRate μ p.1 p.2) atTop (𝓝 (stringTension μ)) ∧
      GlueballSpectrum β μ ν ∧ Real.log 2 ≤ glueballMass μ ∧
      IsLeast (ν.map (fun x => -Real.log x)).support (glueballMass μ) ∧
      Tendsto (effectiveMass (plaquetteCov μ)) atTop (𝓝 (glueballMass μ)) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), EuclideanOS A L ∧
        VectorMeasure (osTransfer (A.system L).toOSData 1) (A.excitation L) ν ∧
        glueballEdge μ ∈ spectrum ℝ (osTransfer (A.system L).toOSData 1) := by
  obtain ⟨_,hs,μ,L,ν,h,hu,hc,t,g,hm,_,_,recon⟩ :=
    sun_3d_glueball_spectrum (k := k) hk hb hw
  exact ⟨μ,L,ν,hu,h,hc,t.rectangles,t,fun R =>
    ⟨t.time R,t.adjacent R,t.transfer R,t.creutz_pos R⟩,hs,t.tension.1,t.tension.2,
    t.area,g,hm,g.energy.2.1,g.decay.effective_limit,recon⟩

theorem threeColors {β : ℝ} (hb : 0 < β) (hw : β ≤ areaEndpoint)
    {μ : ProbabilityMeasure (Config 3)} (h : DLR β μ) :
    (∀ T, Real.log (26/25) ≤ creutzRatio μ 1 T) ∧
    stringTension μ ≤ 15 * glueballMass μ := by
  obtain ⟨_,g,_⟩ := h.glueball_spectrum (by decide) hb hw
  refine ⟨fun T => (h.su3_creutz_one hb hw T).1,?_⟩
  linarith only [h.su3_tension_sub_massBound hb hw, (g.mass_bounds 0).1,
    (g.mass_bounds 0).2.1]

#check Review.commonLaw
#print axioms Review.commonLaw
#check Review.threeColors
#print axioms Review.threeColors
end Review
