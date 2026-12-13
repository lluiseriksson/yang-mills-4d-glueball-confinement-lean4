import YangMills.OS.WilsonDLRSpatial

/-! # A nonconstant closed Wilson plaquette in the DLR state -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

/-- A spatial step, a time step, then the two inverse links back to zero. -/
def mixedSquare : List Letter :=
  [⟨0,some 0,true⟩, ⟨(unitDir 0,0),none,true⟩,
   ⟨up,some 0,false⟩, ⟨0,none,false⟩]

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

theorem square_on_pin (g : Color k) :
    wilsonWord k mixedSquare (pin 0 ((fun _ => g),1)) = g.val.trace / k := by
  have hn : up ≠ 0 := by simp [up]
  have e : (unitDir 0,(0 : ℤ)) ≠ (0 : Point) := by
    intro h
    have H := congrFun (congrArg Prod.fst h) 0
    simp [unitDir] at H
  have he : transport mixedSquare (pin 0 ((fun _ => g),1)) = g := by
    simp [mixedSquare,transport,Letter.eval,read_pin,hn,e]
  simp only [wilsonWord,ContinuousMap.coe_mk,he]

theorem square_nonconstant (hk : 2 ≤ k) (c : ℂ) :
    ∃ x : Config k, wilsonWord k mixedSquare x ≠ c := by
  by_contra! h
  have eq (g : Color k) : g.val.trace / (k : ℂ) = c := (square_on_pin g).symm.trans (h _)
  have he := (div_left_inj' (show (k : ℂ) ≠ 0 by exact_mod_cast NeZero.ne k)).mp
    ((eq (scalarCenterElement k * 1)).trans (eq 1).symm)
  rw [trace_scalarCenter_mul] at he
  have hz : (1 : Color k).val.trace ≠ 0 := by
    change (1 : Matrix (Fin k) (Fin k) ℂ).trace ≠ 0
    simp [NeZero.ne k]
  exact rootOfUnity_ne_one k hk (mul_right_cancel₀ hz (he.trans (one_mul _).symm))

/-- The actual squared complex fluctuation, with the centering constant
arbitrary. In particular take c to be the state's own plaquette mean. -/
theorem DLR.square_fluctuation (h : DLR β μ) (hk : 2 ≤ k) (c : ℂ) :
    0 < expect μ (fun w => ‖wilsonWord k mixedSquare w - c‖ ^ 2) := by
  obtain ⟨x,hx⟩ := square_nonconstant hk c
  apply h.positive_local (S := footprint mixedSquare) (x := x) (by fun_prop)
  · intro w v hw
    exact congrArg (fun z : ℂ => ‖z - c‖ ^ 2) (word_local k mixedSquare w v hw)
  · exact fun _ => sq_nonneg _
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

end YangMills.OS.SpatialGraph.Thermo

namespace YangMills.OS.SpatialGraph
open MeasureTheory Thermo TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

/-- Construction by prescribed-boundary Gibbs probabilities. The same
law works for all exhaustions, all boundary data and all Wilson words. -/
theorem sun_3d_gibbs {k : ℕ} [NeZero k] {β : ℝ} (hk : 2 ≤ k)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    ∃ μ : ProbabilityMeasure (Config k), DLR β μ ∧
      (∀ ν, DLR β ν ↔ ν = μ) ∧
      (∀ R : ℕ → Finset Point, Exhausts R → ∀ w : ℕ → Config k,
        Tendsto (fun i => gibbs (R i) β (w i)) atTop (𝓝 μ)) ∧
      (∀ (R : Finset Point) (F : Config k → ℂ), Integrable F (μ : Measure _) →
        (fun w => meanℂ (gibbs R β w) F) =ᵐ[(μ : Measure _)] (μ : Measure _)[F | outside R k]) ∧
      (∀ c : ℂ, 0 < expect μ (fun w => ‖wilsonWord k mixedSquare w - c‖ ^ 2)) ∧
      (0 < lengthBound β ∧ lengthBound β ≤ 2 / Real.log (5/2)) ∧
      ∀ p q (a : Lattice 3),
        ‖covarianceℂ μ (wilsonWord k p) (wilsonWord k q) (a,0)‖ ≤
          prefactor β (footprint p) (footprint q) (wilsonWord k p) (wilsonWord k q) *
            Real.exp (-((∑ i, (a i).natAbs : ℕ) : ℝ) / lengthBound β) := by
  obtain ⟨μ,h,hu⟩ := unique_dlr k hb hw
  exact ⟨μ,h,fun ν => ⟨hu ν,fun e => e.symm ▸ h⟩,fun _ hr => h.exhaustion hb hw hr,
    fun R _ hf => DLR.conditional_integrable h R hf,h.square_fluctuation hk,
    lengthBound_range hb hw,h.spatial_words hb hw⟩

end YangMills.OS.SpatialGraph
