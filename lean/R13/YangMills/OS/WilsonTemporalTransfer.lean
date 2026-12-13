import YangMills.OS.WilsonLoopSpectrum
import YangMills.OS.WilsonTimeDifferences
import YangMills.OS.WilsonCreutzBounds

/-!
# Temporal transfer and finite Creutz bounds in the Wilson state

All conclusions hold on the same unique strong-coupling DLR probability.
The fixed-width Hilbert spaces come from the reflected rectangular
moments. The Euclidean OS reconstruction is supplied separately.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Thermo TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

namespace Thermo
variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Thermo.Config k)}

structure TemporalConfinement (β : ℝ) (μ : ProbabilityMeasure (Thermo.Config k)) : Prop
    extends StaticConfinement β μ where
  reflected : ∀ R n, HankelPositive (fun t => (staticLoop μ R (t+n)).re)
  transfer : ∀ R, LoopTransfer μ R
  midpoint : ∀ R T d, (staticLoop μ R (T+d)).re ^ 2 ≤
      (staticLoop μ R T).re * (staticLoop μ R (T+d+d)).re ∧
    2 * (staticLoop μ R (T+d)).re ≤ (staticLoop μ R T).re + (staticLoop μ R (T+d+d)).re
  differences : ∀ R, 0 < R → ∀ m T, 0 < timeDifference 1 (fun t => (staticLoop μ R t).re) m T
  ratio : ∀ R, Monotone (timeRatio μ R) ∧
    Tendsto (timeRatio μ R) atTop (𝓝 (Real.exp (-staticPotential μ R)))
  effective : ∀ R, Antitone (effectivePotential μ R) ∧
    ∀ T, effectivePotential μ R T = -Real.log (timeRatio μ R T) ∧
      stringTension μ * R ≤ effectivePotential μ R T ∧
      effectivePotential μ R T ≤ -Real.log (plaquetteMean μ) * R
  real_limit : ∀ R, Tendsto (fun T : ℕ => -(1 / (T : ℝ)) * Real.log (staticLoop μ R T).re)
    atTop (𝓝 (staticPotential μ R))
  sums : ∀ R T, stringTension μ * R ≤ ∑ r ∈ Finset.range R, creutzRatio μ r T
  strip_average : Tendsto (fun p : ℕ × ℕ =>
    (∑ r ∈ Finset.range p.1, creutzRatio μ r p.2) / (p.1 : ℝ)) atTop (𝓝 (stringTension μ))
  creutz_lower : ∀ R T,
    stringTension μ - (effectivePotential μ R T - staticPotential μ R) ≤ creutzRatio μ R T
  creutz_eventually : ∀ R, ∀ c < stringTension μ, ∀ᶠ T in atTop, c < creutzRatio μ R T

theorem DLR.temporal_confinement (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) : TemporalConfinement β μ where
  toStaticConfinement := h.static_confinement hk hb hw
  reflected := h.staticLoop_reflection hk hb hw
  transfer := h.loopTransfer hk hb hw
  midpoint := h.staticLoop_midpoint hk hb hw
  differences _ hr := h.staticLoop_difference_pos hk hb hw hr
  ratio R := ⟨h.timeRatio_monotone hk hb hw R,h.timeRatio_limit hk hb hw R⟩
  effective R := ⟨h.effectivePotential_antitone hk hb hw R,fun T =>
    ⟨h.effectivePotential_forward hk hb hw R T,h.effectivePotential_bounds hk hb hw R T⟩⟩
  real_limit R := (h.staticPotential_real hk hb hw R).2.1
  sums R T := (h.creutzRatio_sum hk hb hw R T).2
  strip_average := h.creutzRatio_average_limit hk hb hw
  creutz_lower := h.creutzRatio_error hk hb hw
  creutz_eventually R _ hc := h.creutzRatio_eventually_gt hk hb hw R hc

end Thermo

theorem sun_3d_temporal_transfer {k : ℕ} [NeZero k] {β : ℝ} (hk : 2 ≤ k)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    5 ≤ stringTensionBound β ∧
    ∃ (μ : ProbabilityMeasure (Thermo.Config k)) (L : Limit hb id μ),
      DLR β μ ∧ (∀ ν, DLR β ν ↔ ν = μ) ∧ Hypercubic μ ∧ TemporalConfinement β μ ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), EuclideanOS A L := by
  obtain ⟨_,hl,μ,L,h,hu,hs,_,os⟩ := sun_3d_static_potential hk hb hw
  exact ⟨hl,μ,L,h,hu,hs,h.temporal_confinement hk hb hw,os⟩

/-- At the positive endpoint the Creutz bound includes T = 1.
The fluctuation, odd rectangle, transfer and OS theory use one law. -/
theorem su3_temporal_transfer :
    0 < areaEndpoint ∧ 0 < Real.log (26/25) ∧
    ∃ (μ : ProbabilityMeasure (Thermo.Config 3)) (L : Limit areaEndpoint_pos id μ),
      DLR areaEndpoint μ ∧ (∀ ν, DLR areaEndpoint ν ↔ ν = μ) ∧ Hypercubic μ ∧
      TemporalConfinement areaEndpoint μ ∧ areaEndpoint / 20 ≤ plaquetteMean μ ∧
      0 < (staticLoop μ 2 3).re ∧ 10 ≤ staticPotential μ 2 ∧
      staticPotential μ 2 ≤ effectivePotential μ 2 3 ∧
      (∀ T, Real.log (26/25) ≤ creutzRatio μ 1 T ∧ Real.log (26/25) ≤ creutzRatio μ T 1) ∧
      0 < TwoSided.expect μ (fun w =>
        ‖wilsonWord 3 mixedSquare w - meanℂ μ (wilsonWord 3 mixedSquare)‖ ^ 2) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), EuclideanOS A L := by
  obtain ⟨hl,μ,L,h,hu,hs,hc,os⟩ :=
    sun_3d_temporal_transfer (k := 3) (by decide) areaEndpoint_pos le_rfl
  refine ⟨areaEndpoint_pos,Real.log_pos (by norm_num),μ,L,h,hu,hs,hc,
    (h.su3_plaquette_lower areaEndpoint_pos le_rfl).1,
    h.staticLoop_pos (by decide) areaEndpoint_pos le_rfl 2 3,?_,
    h.effectivePotential_lower (by decide) areaEndpoint_pos le_rfl 2 3,
    h.su3_creutz_one areaEndpoint_pos le_rfl,h.square_fluctuation (by decide) _,os⟩
  exact le_trans (by norm_num; linarith only [hl]) (hc.linear 2).1

end YangMills.OS.SpatialGraph
