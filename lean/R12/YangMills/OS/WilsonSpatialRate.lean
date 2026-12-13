import YangMills.OS.WilsonSeparation

/-!
# Coupling-dependent exponential rate in lattice units

Retain the activity bound exp(24 β) − 1 through the expansion. A step
spans at most two sites in the taxicab metric. The resulting length
bounds the envelope of the correlation, without asserting optimality.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

def stepFactor (β : ℝ) := 25 * (Real.exp (24*β) - 1)
def decayRate (β : ℝ) := -Real.log (stepFactor β) / 2
def lengthBound (β : ℝ) := (decayRate β)⁻¹

variable {β : ℝ}

theorem stepFactor_pos (hb : 0 < β) : 0 < stepFactor β :=
  mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

theorem stepFactor_le (hw : β ≤ Real.log (393/392) / 4) : stepFactor β ≤ 2/5 := by
  have le : Real.exp (4*β) ≤ 393/392 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    linarith
  have he : Real.exp (24*β) ≤ (393/392 : ℝ)^6 := by
    rw [show 24*β = (6 : ℕ) * (4*β) by norm_num; ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le le 6
  unfold stepFactor
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right he 1) (by norm_num : (0 : ℝ) ≤ 25)).trans
    (by norm_num)

theorem decayRate_lower (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    Real.log (5/2) / 2 ≤ decayRate β := by
  have h := Real.log_le_log (stepFactor_pos hb) (stepFactor_le hw)
  rw [show (2/5 : ℝ) = (5/2 : ℝ)⁻¹ by norm_num,Real.log_inv] at h
  unfold decayRate
  linarith

theorem decayRate_pos (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) : 0 < decayRate β :=
  lt_of_lt_of_le (half_pos (Real.log_pos (by norm_num))) (decayRate_lower hb hw)

theorem lengthBound_range (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < lengthBound β ∧ lengthBound β ≤ 2 / Real.log (5/2) := by
  refine ⟨inv_pos.mpr (decayRate_pos hb hw),?_⟩
  have h := one_div_le_one_div_of_le (half_pos (Real.log_pos (by norm_num)))
    (decayRate_lower hb hw)
  simpa only [lengthBound,one_div,inv_div] using h

theorem stepFactor_exp (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) (d r s : ℕ) :
    stepFactor β ^ ((d-r-s)/2) ≤
      Real.exp (decayRate β * (r + s + 1 : ℝ)) * Real.exp (-(d : ℝ) / lengthBound β) := by
  let n := (d-r-s)/2
  have he : stepFactor β ^ n = Real.exp ((n : ℝ) * Real.log (stepFactor β)) := by
    rw [Real.exp_nat_mul,Real.exp_log (stepFactor_pos hb)]
  have hd : (d : ℝ) ≤ 2 * n + r + s + 1 := by
    exact_mod_cast (show d ≤ 2*n + r + s + 1 by unfold n; omega)
  rw [he,← Real.exp_add,Real.exp_le_exp,lengthBound,div_inv_eq_mul]
  have h := mul_le_mul_of_nonneg_left hd (decayRate_pos hb hw).le
  unfold decayRate at *
  linarith

variable {k : ℕ} [NeZero k] {μ : ProbabilityMeasure (Config k)}
  {F G : C(Config k,ℝ)} {S T : Finset Point}

theorem active_exp_bound (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (A : Finset Point) (a : A) (p : Pair k) :
    0 ≤ active β A a p ∧ active β A a p ≤ Real.exp (24*β) - 1 := by
  refine ⟨(active_bound hb.le hw A a p).1,sub_le_sub_right (Real.exp_le_exp.mpr ?_) _⟩
  have h₁ := (abs_le.mp (action_bound a.val p.1)).2
  have h₂ := (abs_le.mp (action_bound a.val p.2)).2
  nlinarith

/-- This form centers at the actual expectation of the shifted test. -/
theorem LocalLaw.spatial_rate (h : LocalLaw β μ) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (hs : OnSites S F) (ht : OnSites T G) (z : Point) :
    |expect μ (fun w => F w * G (spacetimeShift z w)) - expect μ F * expect μ (shifted z G)| ≤
      2 * ‖F‖ * ‖G‖ * S.card * Real.exp (decayRate β * (radius T + radius S + 1 : ℝ)) *
        Real.exp (-(length₁ z : ℝ) / lengthBound β) := by
  let n := (length₁ z - radius T - radius S)/2
  have hi (x) (hx : x ∈ S) : n ≤ depth (length₁ z - radius T) x :=
    Nat.div_le_div_right (Nat.sub_le_sub_left (le_radius hx) _)
  have he : 0 ≤ Real.exp (24*β) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have H := (h.ball _).boundary_decay_of_activity (h.ball _) he
    (active_exp_bound hb hw _) hs (ht.shifted z) hi (outer_depth z T)
  refine H.trans ?_
  rw [mul_assoc (2 * ‖F‖ * ‖G‖ * (S.card : ℝ))]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shifted_norm z G) (by positivity)) (by positivity))
    (stepFactor_exp hb hw _ _ _) (by positivity) (by positivity)

end YangMills.OS.SpatialGraph.Thermo
