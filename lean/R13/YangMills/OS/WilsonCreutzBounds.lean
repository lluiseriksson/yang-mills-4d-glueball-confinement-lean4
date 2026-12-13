import YangMills.OS.WilsonTemporalConvexity
import YangMills.OS.WilsonPlaquetteBound

/-!
# Finite Creutz estimates

The mixed difference need not have the sign of a pure second difference.
Control its negative contribution by the error in one effective potential
or by the plaquette cost. Sums starting at zero telescope exactly.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

theorem creutzRatio_swap (hs : Hypercubic μ) (R T : ℕ) :
    creutzRatio μ T R = creutzRatio μ R T := by
  rw [creutzRatio,creutzRatio,staticLoop_swap hs (R+1) (T+1),staticLoop_swap hs R T,
    staticLoop_swap hs R (T+1),staticLoop_swap hs (R+1) T,mul_comm ‖staticLoop μ R (T+1)‖]

namespace DLR
variable (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
include h hk hb hw

theorem effectivePotential_bounds (R T : ℕ) :
    stringTension μ * R ≤ effectivePotential μ R T ∧
    effectivePotential μ R T ≤ -Real.log (plaquetteMean μ) * R := by
  constructor
  · refine le_trans ?_ (h.effectivePotential_lower hk hb hw R T)
    cases R with
    | zero => simp [(h.staticPotential_concave hk hb hw).zero]
    | succ r =>
      exact (le_div_iff₀ (by positivity)).mp
        ((h.staticPotential_concave hk hb hw).bounds _ (Nat.succ_pos r)).2
  · refine (h.effectivePotential_antitone hk hb hw R (Nat.zero_le T)).trans ?_
    rw [h.effectivePotential_eq hk hb hw,(h.loopCost_concave hk hb hw R).zero,sub_zero]
    simpa only [Nat.cast_one,mul_one] using (h.loopCost_bounds hk hb hw R 1).2

/-- Finite lower bound with an error going to zero for each fixed R. -/
theorem creutzRatio_error (R T : ℕ) :
    stringTension μ - (effectivePotential μ R T - staticPotential μ R) ≤ creutzRatio μ R T := by
  rw [h.creutzRatio_eq hk hb hw]
  linarith only [h.force_lower hk hb hw R,h.effectivePotential_lower hk hb hw (R+1) T]

theorem creutzRatio_eventually_gt (R : ℕ) {c : ℝ} (hc : c < stringTension μ) :
    ∀ᶠ T in atTop, c < creutzRatio μ R T :=
  (h.creutzRatio_limit hk hb hw R).eventually
    (lt_mem_nhds (hc.trans_le (h.force_lower hk hb hw R)))

/-- Every prefix along either axis has average at least the tension,
including at finite lengths. -/
theorem creutzRatio_sum (R T : ℕ) :
    (∑ r ∈ Finset.range R, creutzRatio μ r T) = effectivePotential μ R T ∧
    stringTension μ * R ≤ ∑ r ∈ Finset.range R, creutzRatio μ r T := by
  have he : (∑ r ∈ Finset.range R, creutzRatio μ r T) = effectivePotential μ R T := by
    simp_rw [h.creutzRatio_eq hk hb hw]
    rw [Finset.sum_range_sub (fun r => effectivePotential μ r T)]
    have hz := h.effectivePotential_bounds hk hb hw 0 T
    simp only [Nat.cast_zero,mul_zero] at hz
    rw [le_antisymm hz.2 hz.1,sub_zero]
  exact ⟨he,((h.effectivePotential_bounds hk hb hw R T).1.trans_eq he.symm)⟩

/-- The arithmetic mean over a growing strip has a joint limit.
The last time difference of the cost lies below its time average. -/
theorem creutzRatio_average_limit :
    Tendsto (fun p : ℕ × ℕ => (∑ r ∈ Finset.range p.1, creutzRatio μ r p.2) / (p.1 : ℝ))
      atTop (𝓝 (stringTension μ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.areaRate_limit hk hb hw) ?_ ?_
  · filter_upwards [eventually_ge_atTop ((1,1) : ℕ × ℕ)] with p hp
    have hr : 0 < p.1 := hp.1
    exact (le_div_iff₀ (by positivity)).mpr (h.creutzRatio_sum hk hb hw p.1 p.2).2
  · filter_upwards [eventually_ge_atTop ((1,1) : ℕ × ℕ)] with p hp
    have ht : 0 < p.2 := hp.2
    dsimp only [areaRate,finitePotential]
    rw [(h.creutzRatio_sum hk hb hw p.1 p.2).1,h.effectivePotential_eq hk hb hw]
    exact div_le_div_of_nonneg_right
      ((le_div_iff₀ (by positivity)).mpr ((h.loopCost_concave hk hb hw p.1).step_le p.2))
      (Nat.cast_nonneg _)

theorem creutzRatio_boundary (T : ℕ) :
    stringTension μ ≤ creutzRatio μ 0 T ∧ stringTension μ ≤ creutzRatio μ T 0 := by
  rw [creutzRatio_swap (h.hypercubic hk hb hw) 0 T]
  have hl : stringTension μ ≤ creutzRatio μ 0 T := by
    simpa using (h.creutzRatio_sum hk hb hw 1 T).2
  exact ⟨hl,hl⟩

/-- A sufficient condition for a uniform-in-time lower bound. It
compares one extra power of the area factor against the plaquette. -/
theorem creutzRatio_ge_log (R T : ℕ) {c : ℝ} (hc : 0 < c)
    (he : c * areaFactor β ^ (R+1) ≤ plaquetteMean μ ^ R) :
    Real.log c ≤ creutzRatio μ R T := by
  have hl := Real.log_le_log (mul_pos hc (pow_pos (areaFactor_pos hb) _)) he
  rw [Real.log_mul hc.ne' (pow_pos (areaFactor_pos hb) _).ne',Real.log_pow,Real.log_pow] at hl
  have hu := (h.staticPotential_lower hk hb hw (R+1)).trans
    (h.effectivePotential_lower hk hb hw (R+1) T)
  unfold stringTensionBound at hu
  rw [h.creutzRatio_eq hk hb hw]
  linarith only [hl,hu,(h.effectivePotential_bounds hk hb hw R T).2]

end DLR

namespace DLR
variable {ν : ProbabilityMeasure (Config 3)}
variable (h : DLR β ν) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
include h hb hw

/-- This includes the four positive rectangles of sizes 1×1, 1×2,
2×1 and 2×2 throughout the entire coupling window. -/
theorem su3_creutz_one (T : ℕ) :
    Real.log (26/25) ≤ creutzRatio ν 1 T ∧ Real.log (26/25) ≤ creutzRatio ν T 1 := by
  rw [creutzRatio_swap (h.hypercubic (by decide) hb hw) 1 T]
  have hl := h.creutzRatio_ge_log (by decide) hb hw 1 T (by norm_num : (0:ℝ) < 26/25)
    (by rw [pow_one]; exact (h.su3_plaquette_lower hb hw).2)
  exact ⟨hl,hl⟩

/-- At every prescribed width, a smaller explicit coupling window
gives strict positivity for every time, with no limiting argument. -/
theorem su3_creutz_strip (R T : ℕ) (hr : 18 * β * 180^R ≤ 1) :
    Real.log 2 ≤ creutzRatio ν R T := by
  have hq : areaFactor β ≤ 9 * β := by
    rw [areaFactor,div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hb.le,hb]
  have hp := (h.su3_plaquette_lower hb hw).1
  apply h.creutzRatio_ge_log (by decide) hb hw R T (by norm_num)
  calc
    _ ≤ 2 * (9*β) ^ (R+1) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (areaFactor_pos hb).le hq _) (by norm_num)
    _ = (18 * β * 180^R) * (β/20)^R := by
      rw [mul_assoc (18*β),← mul_pow,show 180 * (β/20) = 9*β by ring,pow_succ]
      ring
    _ ≤ 1 * plaquetteMean ν ^ R := mul_le_mul hr (pow_le_pow_left₀ (by positivity) hp R)
      (by positivity) zero_le_one
    _ = _ := one_mul _

end DLR
end YangMills.OS.SpatialGraph.Thermo
