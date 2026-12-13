import YangMills.OS.WilsonRectangleMoments
import YangMills.OS.WilsonRectangleSymmetry
import YangMills.OS.WilsonSlopes

/-!
# Strict positivity and two-sided bounds for every rectangle

Log-convexity propagates the R10 plaquette lower bound first along a
strip, then across the full rectangle by interchange of the axes.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

def plaquetteMean (μ : ProbabilityMeasure (Config k)) := (staticLoop μ 1 1).re

/-- All rectangles are real and positive with a lower bound determined
by one mixed unit square on the same law. -/
def RectangleBounds (β : ℝ) (μ : ProbabilityMeasure (Config k)) : Prop :=
  ∀ (x : Point) (i j : Axis), i ≠ j → ∀ a b : ℕ,
    let z := meanℂ μ (wilsonWord k (rectangleWord x i j a b))
    z.im = 0 ∧ 0 < plaquetteMean μ ^ (a*b) ∧ plaquetteMean μ ^ (a*b) ≤ z.re ∧
      ‖z‖ ≤ areaFactor β ^ (a*b)

namespace DLR
variable (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
include h hk hb hw

theorem staticLoop_logConvex (R T : ℕ) :
    (staticLoop μ R (T+1)).re ^ 2 ≤ (staticLoop μ R T).re * (staticLoop μ R (T+2)).re := by
  obtain ⟨ν,L,_,hu,_⟩ := sun_3d_dlr hk hb hw (k := k)
  rw [(hu μ).mp h]
  exact L.staticLoop_logConvex R T

theorem plaquetteMean_pos : 0 < plaquetteMean μ :=
  h.unit_rectangle_positive hk hb hw 0 (i := some 0) (j := none) (by decide)

theorem staticLoop_lower (R T : ℕ) : plaquetteMean μ ^ (R*T) ≤ (staticLoop μ R T).re := by
  have hp := h.plaquetteMean_pos hk hb hw
  have strip (r : ℕ) (hr : 0 < (staticLoop μ r 1).re) (t : ℕ) :
      (staticLoop μ r 1).re ^ t ≤ (staticLoop μ r t).re :=
    moment_lower (u := fun n => (staticLoop μ r n).re) (by simp [staticLoop_zero])
      hr (h.staticLoop_logConvex hk hb hw r) t
  have e : plaquetteMean μ ^ R ≤ (staticLoop μ R 1).re := by
    rw [staticLoop_swap (h.hypercubic hk hb hw) 1 R]
    exact strip 1 hp R
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_pos hp R).le e T).trans (strip R ((pow_pos hp R).trans_le e) T)

theorem staticLoop_pos (R T : ℕ) : 0 < (staticLoop μ R T).re :=
  (pow_pos (h.plaquetteMean_pos hk hb hw) _).trans_le (h.staticLoop_lower hk hb hw R T)

theorem norm_staticLoop (R T : ℕ) : ‖staticLoop μ R T‖ = (staticLoop μ R T).re := by
  have e := Complex.conj_eq_iff_re.mp (staticLoop_real (h.hypercubic hk hb hw) R T)
  exact (congrArg norm e.symm).trans (Complex.norm_of_nonneg (h.staticLoop_pos hk hb hw R T).le)

theorem norm_staticLoop_pos (R T : ℕ) : 0 < ‖staticLoop μ R T‖ :=
  (h.staticLoop_pos hk hb hw R T).trans_eq (h.norm_staticLoop hk hb hw R T).symm

theorem rectangle_bounds : RectangleBounds β μ := by
  intro x i j hij a b
  dsimp only
  constructor
  · rw [rectangleMean_eq (h.hypercubic hk hb hw) x hij]
    exact Complex.conj_eq_iff_im.mp (staticLoop_real (h.hypercubic hk hb hw) a b)
  refine ⟨pow_pos (h.plaquetteMean_pos hk hb hw) _,?_,h.rectangle_power hk hb hw x hij a b⟩
  rw [rectangleMean_eq (h.hypercubic hk hb hw) x hij]
  exact h.staticLoop_lower hk hb hw a b

theorem rectangle_positive (x : Point) {i j : Axis} (hij : i ≠ j) (a b : ℕ) :
    0 < (meanℂ μ (wilsonWord k (rectangleWord x i j a b))).re := by
  rw [rectangleMean_eq (h.hypercubic hk hb hw) x hij]
  exact h.staticLoop_pos hk hb hw a b

end DLR
end YangMills.OS.SpatialGraph.Thermo
