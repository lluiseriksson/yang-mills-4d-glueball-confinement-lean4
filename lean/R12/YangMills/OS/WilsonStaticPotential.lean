import YangMills.OS.WilsonRectangleLower

/-!
# Static quark-antiquark potential in lattice units

The logarithm is applied to the modulus of the complex expectation.
Strict positivity and two-sided bounds justify real-valued limits.
Only positive time lengths are used for finite-time averages.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open Filter Topology MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

def loopCost (μ : ProbabilityMeasure (Config k)) (R T : ℕ) :=
  -Real.log ‖staticLoop μ R T‖

def finitePotential (μ : ProbabilityMeasure (Config k)) (R T : ℕ) := loopCost μ R T / T

/-- The static potential, defined as a liminf over integer Euclidean times. -/
def staticPotential (μ : ProbabilityMeasure (Config k)) (R : ℕ) :=
  liminf (finitePotential μ R) atTop

/-- The adjacent-time estimator also converges to the static potential. -/
def effectivePotential (μ : ProbabilityMeasure (Config k)) (R T : ℕ) :=
  Real.log (‖staticLoop μ R T‖ / ‖staticLoop μ R (T+1)‖)

/-- The string tension of the law, distinct from the computable lower bound. -/
def stringTension (μ : ProbabilityMeasure (Config k)) :=
  liminf (fun R : ℕ => staticPotential μ R / R) atTop

theorem finitePotential_eq (μ : ProbabilityMeasure (Config k)) (R T : ℕ) :
    finitePotential μ R T = -(1 / (T : ℝ)) * Real.log ‖staticLoop μ R T‖ := by
  unfold finitePotential loopCost
  ring

theorem loopCost_swap (hs : Hypercubic μ) (R T : ℕ) : loopCost μ T R = loopCost μ R T := by
  rw [loopCost,loopCost,staticLoop_swap hs R T]

namespace DLR
variable (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
include h hk hb hw

theorem loopCost_bounds (R T : ℕ) :
    stringTensionBound β * R * T ≤ loopCost μ R T ∧
    loopCost μ R T ≤ -Real.log (plaquetteMean μ) * R * T := by
  have hp := h.norm_staticLoop_pos hk hb hw R T
  have hu : ‖staticLoop μ R T‖ ≤ Real.exp (-stringTensionBound β * (R*T : ℕ)) :=
    h.area_law hk hb hw 0 (i := some 0) (j := none) (by decide) R T
  have hl : plaquetteMean μ ^ (R*T) ≤ ‖staticLoop μ R T‖ := by
    rw [h.norm_staticLoop hk hb hw]
    exact h.staticLoop_lower hk hb hw R T
  have a := Real.log_le_log hp hu
  have b := Real.log_le_log (pow_pos (h.plaquetteMean_pos hk hb hw) _) hl
  rw [Real.log_exp,Nat.cast_mul] at a
  rw [Real.log_pow,Nat.cast_mul] at b
  unfold loopCost
  constructor <;> linarith only [a,b]

theorem finitePotential_bounds (R T : ℕ) (ht : 0 < T) :
    stringTensionBound β * R ≤ finitePotential μ R T ∧
    finitePotential μ R T ≤ -Real.log (plaquetteMean μ) * R := by
  obtain ⟨hl,hu⟩ := h.loopCost_bounds hk hb hw R T
  exact ⟨(le_div_iff₀ (by positivity)).mpr hl,(div_le_iff₀ (by positivity)).mpr hu⟩

theorem loopCost_concave (R : ℕ) :
    ConcaveCost (loopCost μ R) (stringTensionBound β * R) := by
  refine ⟨by simp [loopCost,staticLoop_zero],?_,fun T => (h.loopCost_bounds hk hb hw R T).1⟩
  intro T
  have hc := Real.log_le_log (pow_pos (h.staticLoop_pos hk hb hw R (T+1)) 2)
    (h.staticLoop_logConvex hk hb hw R T)
  rw [Real.log_pow,Real.log_mul (h.staticLoop_pos hk hb hw R T).ne'
    (h.staticLoop_pos hk hb hw R (T+2)).ne',Nat.cast_ofNat] at hc
  simp only [loopCost,h.norm_staticLoop hk hb hw]
  linarith only [hc]

theorem staticPotential_limit (R : ℕ) :
    Tendsto (finitePotential μ R) atTop (𝓝 (staticPotential μ R)) :=
  (h.loopCost_concave hk hb hw R).average_limit

theorem staticPotential_lower (R : ℕ) :
    stringTensionBound β * R ≤ staticPotential μ R :=
  ((h.loopCost_concave hk hb hw R).bounds 1 one_pos).1

theorem staticPotential_le_finite (R T : ℕ) (ht : 0 < T) :
    staticPotential μ R ≤ finitePotential μ R T :=
  ((h.loopCost_concave hk hb hw R).bounds T ht).2

theorem staticPotential_upper (R : ℕ) :
    staticPotential μ R ≤ -Real.log (plaquetteMean μ) * R :=
  (h.staticPotential_le_finite hk hb hw R 1 one_pos).trans
    (h.finitePotential_bounds hk hb hw R 1 one_pos).2

theorem staticPotential_pos {R : ℕ} (hr : 0 < R) : 0 < staticPotential μ R :=
  (mul_pos (stringTension_pos hb hw) (by positivity)).trans_le
    (h.staticPotential_lower hk hb hw R)

theorem effectivePotential_eq (R T : ℕ) :
    effectivePotential μ R T = loopCost μ R (T+1) - loopCost μ R T := by
  rw [effectivePotential,Real.log_div (h.norm_staticLoop_pos hk hb hw R T).ne'
    (h.norm_staticLoop_pos hk hb hw R (T+1)).ne',loopCost,loopCost]
  ring

theorem effectivePotential_limit (R : ℕ) :
    Tendsto (effectivePotential μ R) atTop (𝓝 (staticPotential μ R)) :=
  (h.loopCost_concave hk hb hw R).difference_limit.congr'
    (Eventually.of_forall fun T => (h.effectivePotential_eq hk hb hw R T).symm)

theorem effectivePotential_lower (R T : ℕ) :
    staticPotential μ R ≤ effectivePotential μ R T := by
  rw [h.effectivePotential_eq hk hb hw]
  exact (h.loopCost_concave hk hb hw R).step_ge T

theorem staticPotential_concave :
    ConcaveCost (staticPotential μ) (stringTensionBound β) := by
  refine ⟨?_,?_,h.staticPotential_lower hk hb hw⟩
  · have hl := h.staticPotential_lower hk hb hw 0
    have hu := h.staticPotential_upper hk hb hw 0
    exact le_antisymm (by simpa using hu) (by simpa using hl)
  · intro R
    have ht := h.staticPotential_limit hk hb hw
    apply le_of_tendsto_of_tendsto ((ht (R+2)).sub (ht (R+1))) ((ht (R+1)).sub (ht R))
    refine Eventually.of_forall fun T => ?_
    dsimp only [finitePotential]
    rw [← sub_div,← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hs := h.hypercubic hk hb hw
    rw [loopCost_swap hs T (R+2),loopCost_swap hs T (R+1),loopCost_swap hs T R]
    exact (h.loopCost_concave hk hb hw T).concave R

theorem stringTension_limit :
    Tendsto (fun R : ℕ => staticPotential μ R / R) atTop (𝓝 (stringTension μ)) :=
  (h.staticPotential_concave hk hb hw).average_limit

theorem stringTension_bounds :
    stringTensionBound β ≤ stringTension μ ∧ stringTension μ ≤ -Real.log (plaquetteMean μ) := by
  obtain ⟨hl,hu⟩ := (h.staticPotential_concave hk hb hw).bounds 1 one_pos
  refine ⟨hl,hu.trans ?_⟩
  simpa using h.staticPotential_upper hk hb hw 1

theorem stringTension_positive : 0 < stringTension μ :=
  (stringTension_pos hb hw).trans_le (h.stringTension_bounds hk hb hw).1

theorem force_limit :
    Tendsto (fun R => staticPotential μ (R+1) - staticPotential μ R) atTop (𝓝 (stringTension μ)) :=
  (h.staticPotential_concave hk hb hw).difference_limit

theorem force_lower (R : ℕ) :
    stringTension μ ≤ staticPotential μ (R+1) - staticPotential μ R :=
  (h.staticPotential_concave hk hb hw).step_ge R

end DLR
end YangMills.OS.SpatialGraph.Thermo
