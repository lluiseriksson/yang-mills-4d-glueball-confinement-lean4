import YangMills.OS.WilsonStaticPotential

/-!
# Large rectangles and Creutz ratios

The cost per plaquette converges as both lengths go to infinity with
no aspect-ratio restriction. For the mixed finite difference the limit
in time is taken at fixed separation.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open Filter Topology MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

def areaRate (μ : ProbabilityMeasure (Config k)) (R T : ℕ) :=
  finitePotential μ R T / R

theorem areaRate_eq (μ : ProbabilityMeasure (Config k)) (R T : ℕ) :
    areaRate μ R T = -Real.log ‖staticLoop μ R T‖ / (↑(R*T : ℕ) : ℝ) := by
  rw [areaRate,finitePotential,loopCost,Nat.cast_mul]
  ring

/-- Minus the logarithm of the ratio with the two diagonal rectangles
in the numerator. The four sizes start at (R,T). -/
def creutzRatio (μ : ProbabilityMeasure (Config k)) (R T : ℕ) :=
  -Real.log ((‖staticLoop μ (R+1) (T+1)‖ * ‖staticLoop μ R T‖) /
    (‖staticLoop μ (R+1) T‖ * ‖staticLoop μ R (T+1)‖))

namespace DLR
variable (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
include h hk hb hw

theorem areaRate_lower {R T : ℕ} (hr : 0 < R) (ht : 0 < T) :
    stringTension μ ≤ areaRate μ R T :=
  ((h.staticPotential_concave hk hb hw).bounds R hr).2.trans
    (div_le_div_of_nonneg_right (h.staticPotential_le_finite hk hb hw R T ht) (by positivity))

theorem areaRate_antitone {R T r t : ℕ} (hr : 0 < r) (ht : 0 < t) (hR : r ≤ R) (hT : t ≤ T) :
    areaRate μ R T ≤ areaRate μ r t := by
  have oneSide (a : ℕ) {b d : ℕ} (hb' : 0 < b) (hd : b ≤ d) :
      areaRate μ a d ≤ areaRate μ a b := by
    obtain _|b := b
    · omega
    obtain _|d := d
    · omega
    exact div_le_div_of_nonneg_right ((h.loopCost_concave hk hb hw a).averages
      (Nat.le_of_succ_le_succ hd)) (by positivity)
  have swap (a b : ℕ) : areaRate μ a b = areaRate μ b a := by
    rw [areaRate_eq,areaRate_eq,staticLoop_swap (h.hypercubic hk hb hw) b a,Nat.mul_comm]
  exact (oneSide R ht hT).trans ((swap _ _).le.trans
    ((oneSide t hr hR).trans (swap _ _).le))

/-- The product order requires both lengths to grow, independently. -/
theorem areaRate_limit :
    Tendsto (fun p : ℕ × ℕ => areaRate μ p.1 p.2) atTop (𝓝 (stringTension μ)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [eventually_ge_atTop ((1,1) : ℕ × ℕ)] with p hp
    exact hl.trans_le (h.areaRate_lower hk hb hw hp.1 hp.2)
  · intro u hu
    obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop 0).and
      ((h.stringTension_limit hk hb hw).eventually (gt_mem_nhds hu))).exists
    obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop 0).and
      (((h.staticPotential_limit hk hb hw r).div_const (r : ℝ)).eventually
        (gt_mem_nhds hr'))).exists
    filter_upwards [eventually_ge_atTop (r,t)] with p hp
    exact (h.areaRate_antitone hk hb hw hr ht hp.1 hp.2).trans_lt ht'

theorem creutzRatio_eq (R T : ℕ) :
    creutzRatio μ R T = effectivePotential μ (R+1) T - effectivePotential μ R T := by
  have hp := h.norm_staticLoop_pos hk hb hw
  have e (r t : ℕ) := (hp r t).ne'
  unfold creutzRatio effectivePotential
  rw [Real.log_div (mul_ne_zero (e _ _) (e _ _)) (mul_ne_zero (e _ _) (e _ _)),
    Real.log_mul (e _ _) (e _ _),Real.log_mul (e _ _) (e _ _),
    Real.log_div (e _ _) (e _ _),Real.log_div (e _ _) (e _ _)]
  ring

theorem creutzRatio_limit (R : ℕ) :
    Tendsto (creutzRatio μ R) atTop
      (𝓝 (staticPotential μ (R+1) - staticPotential μ R)) :=
  ((h.effectivePotential_limit hk hb hw (R+1)).sub (h.effectivePotential_limit hk hb hw R)).congr'
    (Eventually.of_forall fun T => (h.creutzRatio_eq hk hb hw R T).symm)

theorem creutzRatio_eventually_pos (R : ℕ) :
    ∀ᶠ T in atTop, 0 < creutzRatio μ R T :=
  (h.creutzRatio_limit hk hb hw R).eventually
    (lt_mem_nhds ((h.stringTension_positive hk hb hw).trans_le (h.force_lower hk hb hw R)))

end DLR
end YangMills.OS.SpatialGraph.Thermo
