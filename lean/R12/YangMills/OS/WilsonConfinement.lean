import YangMills.OS.WilsonStringTension

/-!
# Static confinement in the unique strongly coupled Wilson state

One law gives positive rectangular means, finite real static energies,
a positive asymptotic string tension and the R9 OS reconstruction.
All lengths are in lattice units.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Thermo TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

namespace Thermo
variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

/-- Read the potential in any translated, signed and permuted plane. -/
theorem staticPotential_frame (hs : Hypercubic μ) (f : LatticeFrame)
    (x : Point) {i j : Axis} (hij : i ≠ j) (R : ℕ) :
    (liminf (fun T : ℕ => -(1 / (T : ℝ)) * Real.log
      ‖meanℂ μ (wilsonWord k ((rectangleWord x i j R T).map f.letter))‖) atTop) =
      staticPotential μ R := by
  simp only [f.word_mean hs,rectangleMean_eq hs x hij,← finitePotential_eq]
  rfl

/-- Both limits and the finite-time inequalities concern the complex
expectation of the same normalized Wilson word. -/
structure StaticConfinement (β : ℝ) (μ : ProbabilityMeasure (Config k)) : Prop where
  plaquette : 0 < plaquetteMean μ
  rectangles : RectangleBounds β μ
  finite : ∀ R T : ℕ, 0 < T →
    stringTensionBound β * R ≤ finitePotential μ R T ∧
    finitePotential μ R T ≤ -Real.log (plaquetteMean μ) * R
  time : ∀ R, Tendsto (finitePotential μ R) atTop (𝓝 (staticPotential μ R))
  adjacent : ∀ R, Tendsto (effectivePotential μ R) atTop (𝓝 (staticPotential μ R))
  linear : ∀ R, stringTensionBound β * R ≤ staticPotential μ R ∧
    staticPotential μ R ≤ -Real.log (plaquetteMean μ) * R
  concave : ConcaveCost (staticPotential μ) (stringTensionBound β)
  increasing : StrictMono (staticPotential μ)
  unbounded : Tendsto (staticPotential μ) atTop atTop
  tension : stringTensionBound β ≤ stringTension μ ∧ stringTension μ ≤ -Real.log (plaquetteMean μ)
  slope : Tendsto (fun R : ℕ => staticPotential μ R / R) atTop (𝓝 (stringTension μ))
  area : Tendsto (fun p : ℕ × ℕ => areaRate μ p.1 p.2) atTop (𝓝 (stringTension μ))
  force : ∀ R, stringTension μ ≤ staticPotential μ (R+1) - staticPotential μ R
  force_limit : Tendsto (fun R => staticPotential μ (R+1) - staticPotential μ R)
    atTop (𝓝 (stringTension μ))
  creutz : ∀ R, Tendsto (creutzRatio μ R) atTop (𝓝 (staticPotential μ (R+1) - staticPotential μ R))
  creutz_pos : ∀ R, ∀ᶠ T in atTop, 0 < creutzRatio μ R T

theorem DLR.static_confinement (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) : StaticConfinement β μ := by
  refine ⟨h.plaquetteMean_pos hk hb hw,h.rectangle_bounds hk hb hw,
    h.finitePotential_bounds hk hb hw,h.staticPotential_limit hk hb hw,
    h.effectivePotential_limit hk hb hw,fun R =>
      ⟨h.staticPotential_lower hk hb hw R,h.staticPotential_upper hk hb hw R⟩,
    h.staticPotential_concave hk hb hw,?_,?_,h.stringTension_bounds hk hb hw,
    h.stringTension_limit hk hb hw,h.areaRate_limit hk hb hw,h.force_lower hk hb hw,
    h.force_limit hk hb hw,h.creutzRatio_limit hk hb hw,h.creutzRatio_eventually_pos hk hb hw⟩
  · exact strictMono_nat_of_lt_succ fun R => sub_pos.mp
      ((h.stringTension_positive hk hb hw).trans_le (h.force_lower hk hb hw R))
  · exact tendsto_atTop_mono (h.staticPotential_lower hk hb hw)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (stringTension_pos hb hw))

end Thermo

/-- No assumption about a candidate state, signs of loops or existence
of limits. The only hypotheses are the R10 color and coupling bounds. -/
theorem sun_3d_static_potential {k : ℕ} [NeZero k] {β : ℝ} (hk : 2 ≤ k)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < stringTensionBound β ∧ 5 ≤ stringTensionBound β ∧
    ∃ (μ : ProbabilityMeasure (Config k)) (L : Limit hb id μ),
      DLR β μ ∧ (∀ ν, DLR β ν ↔ ν = μ) ∧ Hypercubic μ ∧ StaticConfinement β μ ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), EuclideanOS A L := by
  obtain ⟨hp,hl,μ,L,h,hu,hs,_,_,os⟩ := sun_3d_area_law hk hb hw
  exact ⟨hp,hl,μ,L,h,hu,hs,h.static_confinement hk hb hw,os⟩

/-- SU(3) at the nonzero endpoint, including an odd-time 2 by 3
rectangle and a nonconstant mixed square on this same law. -/
theorem su3_static_potential :
    0 < areaEndpoint ∧
    ∃ (μ : ProbabilityMeasure (Config 3)) (_ : Limit areaEndpoint_pos id μ),
      DLR areaEndpoint μ ∧ (∀ ν, DLR areaEndpoint ν ↔ ν = μ) ∧ Hypercubic μ ∧
      StaticConfinement areaEndpoint μ ∧ 5 ≤ stringTension μ ∧
      0 < (staticLoop μ 2 3).re ∧ ‖staticLoop μ 2 3‖ ≤ (1/180 : ℝ)^6 ∧
      10 ≤ staticPotential μ 2 ∧ staticPotential μ 2 ≤ finitePotential μ 2 3 ∧
      0 < expect μ (fun w => ‖wilsonWord 3 mixedSquare w - meanℂ μ (wilsonWord 3 mixedSquare)‖ ^ 2) := by
  obtain ⟨_,hl,μ,L,h,hu,hs,hc,_⟩ :=
    sun_3d_static_potential (k := 3) (by decide) areaEndpoint_pos le_rfl
  refine ⟨areaEndpoint_pos,μ,L,h,hu,hs,hc,hl.trans hc.tension.1,
    h.staticLoop_pos (by decide) areaEndpoint_pos le_rfl 2 3,?_,?_,
    h.staticPotential_le_finite (by decide) areaEndpoint_pos le_rfl 2 3 (by decide),
    h.square_fluctuation (by decide) _⟩
  · exact (h.rectangle_power (by decide) areaEndpoint_pos le_rfl 0 (i := some 0) (j := none)
      (by decide) 2 3).trans
        (pow_le_pow_left₀ (areaFactor_pos areaEndpoint_pos).le (areaFactor_le le_rfl) _)
  · exact le_trans (by norm_num; linarith) (hc.linear 2).1

end YangMills.OS.SpatialGraph
