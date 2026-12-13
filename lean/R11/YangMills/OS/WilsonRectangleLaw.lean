import YangMills.OS.WilsonRectangle
import YangMills.OS.WilsonAreaDecay
import YangMills.OS.WilsonEuclideanOS

/-!
# Rectangular Wilson-loop area law in lattice units

The basic bound holds for every DLR witness at these couplings and
every ordered pair of distinct axes. R9 also transports it to arbitrary
signed lattice frames, with the backward-link convention built in.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

theorem DLR.rectangle_power (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (x : Point) {i j : Axis} (hij : i ≠ j) (a b : ℕ) :
    ‖meanℂ μ (wilsonWord k (rectangleWord x i j a b))‖ ≤ areaFactor β ^ (a * b) := by
  simpa only [rectangle_area] using
    Center.charge_decay h.localLaw hk hb hw (Center.rectangle_charged x hij a b)

theorem DLR.area_law (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (x : Point) {i j : Axis} (hij : i ≠ j) (a b : ℕ) :
    ‖meanℂ μ (wilsonWord k (rectangleWord x i j a b))‖ ≤
      Real.exp (-stringTensionBound β * (a * b : ℕ)) := by
  rw [stringTensionBound,neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (areaFactor_pos hb)]
  exact h.rectangle_power hk hb hw x hij a b

theorem DLR.area_law_frame (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (f : LatticeFrame) (x : Point)
    {i j : Axis} (hij : i ≠ j) (a b : ℕ) :
    ‖meanℂ μ (wilsonWord k ((rectangleWord x i j a b).map f.letter))‖ ≤
      Real.exp (-stringTensionBound β * (a * b : ℕ)) := by
  rw [f.word_mean (h.hypercubic hk hb hw)]
  exact h.area_law hk hb hw x hij a b

end YangMills.OS.SpatialGraph.Thermo
