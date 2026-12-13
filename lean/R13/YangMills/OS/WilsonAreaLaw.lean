import YangMills.OS.WilsonRectangleLaw
import YangMills.OS.WilsonPlaquetteMean

/-!
# Strong-coupling area law on the unique infinite-volume Wilson state

All lengths and areas are in lattice units. The exponent is a proved
lower bound on the rate in an upper envelope for the normalized complex
trace. No asymptotic equality or continuum limit is asserted.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph

open MeasureTheory Thermo TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

namespace Thermo

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

theorem DLR.unit_rectangle_positive (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (x : Point) {i j : Axis} (hij : i ≠ j) :
    0 < (meanℂ μ (wilsonWord k (rectangleWord x i j 1 1))).re := by
  rw [rectangle_unit]
  exact Center.square_positive h (h.hypercubic hk hb hw) hk hb x hij

theorem mixed_rectangle : rectangleWord 0 (some 0) none 1 1 = mixedSquare := by
  simp [rectangle_unit,Center.square,basis,mixedSquare]

/-- The nonzero upper endpoint of the strong-coupling window. -/
def areaEndpoint : ℝ := Real.log (393/392) / 4

theorem areaEndpoint_pos : 0 < areaEndpoint :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

end Thermo

/-- The bound has prefactor one, simultaneously for every base, plane
and pair of side lengths. The OS conclusion concerns the very same law. -/
theorem sun_3d_area_law {k : ℕ} [NeZero k] {β : ℝ} (hk : 2 ≤ k)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < stringTensionBound β ∧ 5 ≤ stringTensionBound β ∧
    ∃ (μ : ProbabilityMeasure (Config k)) (L : Limit hb id μ),
      DLR β μ ∧ (∀ ν, DLR β ν ↔ ν = μ) ∧ Hypercubic μ ∧
      (∀ (x : Point) (i j : Axis), i ≠ j → ∀ a b : ℕ,
        ‖meanℂ μ (wilsonWord k (rectangleWord x i j a b))‖ ≤
          Real.exp (-stringTensionBound β * (a * b : ℕ))) ∧
      (∀ (x : Point) (i j : Axis), i ≠ j →
        0 < (meanℂ μ (wilsonWord k (rectangleWord x i j 1 1))).re) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), EuclideanOS A L := by
  obtain ⟨_,_,μ,L,h,hu,_,H,ng,ip,cs,A,R⟩ := sun_3d_euclidean_os hk hb hw
  exact ⟨stringTension_pos hb hw,stringTension_lower hb hw,μ,L,h,hu,R.symmetry,
    fun x _ _ hij => h.area_law hk hb hw x hij,
    fun x _ _ hij => h.unit_rectangle_positive hk hb hw x hij,H,ng,ip,cs,A,R⟩

/-- SU(3) at the endpoint. The actual mixed plaquette has strictly
positive real mean and a strictly positive centered fluctuation. -/
theorem su3_area_law :
    0 < areaEndpoint ∧ 5 ≤ stringTensionBound areaEndpoint ∧
    ∃ (μ : ProbabilityMeasure (Config 3)) (_ : Limit areaEndpoint_pos id μ),
      DLR areaEndpoint μ ∧ (∀ ν, DLR areaEndpoint ν ↔ ν = μ) ∧ Hypercubic μ ∧
      0 < (meanℂ μ (wilsonWord 3 mixedSquare)).re ∧
      0 < expect μ (fun w => ‖wilsonWord 3 mixedSquare w - meanℂ μ (wilsonWord 3 mixedSquare)‖ ^ 2) ∧
      ∀ (x : Point) (i j : Axis), i ≠ j → ∀ a b : ℕ,
        ‖meanℂ μ (wilsonWord 3 (rectangleWord x i j a b))‖ ≤
          Real.exp (-5 * (a * b : ℕ)) := by
  obtain ⟨_,hl,μ,L,h,hu,hs,ha,hp,_⟩ :=
    sun_3d_area_law (k := 3) (by decide) areaEndpoint_pos le_rfl
  have he := hp 0 (some 0) none (by decide)
  rw [mixed_rectangle] at he
  refine ⟨areaEndpoint_pos,hl,μ,L,h,hu,hs,he,h.square_fluctuation (by decide) _,?_⟩
  intro x i j hij a b
  exact (ha x i j hij a b).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hl) (by positivity)))

end YangMills.OS.SpatialGraph
