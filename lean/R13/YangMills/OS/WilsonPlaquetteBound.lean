import YangMills.OS.WilsonIncidentVariance
import YangMills.OS.WilsonRectangleLower
import YangMills.ClayCore.SchurNormOne
import YangMills.ClayCore.SchurMomentVanishing

/-!
# A quantitative plaquette lower bound

The single-link tilt controls the mean by the second moment. For SU(3)
Schur orthogonality and the center selection rule give the exact real
Haar variance, hence a bound strong enough to compare p with q².
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Center
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

private theorem tilt_lower (hb : 0 < β) (t : ℝ) (ht : t ≤ 6) :
    Real.exp (-6*β) * β * t^2 ≤ t - Real.exp (-(β*t)) * t := by
  rcases le_total 0 t with hp|hn
  · have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (β*t))
      (Real.exp_pos (-(β*t))).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hl
    have hu := Real.exp_le_exp.mpr (show -6*β ≤ -(β*t) by nlinarith)
    have he := mul_le_mul_of_nonneg_right hu (mul_nonneg hb.le hp)
    linarith only [mul_le_mul_of_nonneg_right hl hp,mul_le_mul_of_nonneg_right he hp]
  · have he := Real.exp_le_one_iff.mpr (show -6*β ≤ 0 by linarith)
    linarith only [mul_le_mul_of_nonpos_right (Real.add_one_le_exp (-(β*t))) hn,
      mul_le_mul_of_nonneg_right he (mul_nonneg hb.le (sq_nonneg t))]

theorem DLR.plaquetteMean_lower (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) :
    Real.exp (-78*β) * β * traceVariance k ≤ plaquetteMean μ := by
  let K := incidentAction (k := k) none 0
  have he : TwoSided.expect μ K = 6 * plaquetteMean μ := by
    have hs := h.hypercubic hk hb hw
    rw [show K = incidentAction (k := k) none 0 from rfl,
      incident_mean hs 0 (j := some 0) (by decide),← rectangle_unit,
      rectangleMean_eq hs 0 (by decide)]
    rfl
  have hz := incident_tilt_zero h.localLaw hk none 0
  have le : Real.exp (-6*β) * β * TwoSided.expect μ (fun w => K w ^ 2) ≤ TwoSided.expect μ K := by
    unfold TwoSided.expect at hz ⊢
    conv_rhs => rw [← sub_zero (∫ w, K w ∂(μ : Measure _)),← hz]
    rw [← integral_const_mul,← integral_sub (test_integrable (continuous_incident _ _))
      (test_integrable (by fun_prop))]
    refine integral_mono (test_integrable (by unfold K; fun_prop))
      (test_integrable (by fun_prop)) fun w =>
        tilt_lower hb _ (le_of_abs_le (incident_bound none 0 w))
  rw [he] at le
  have hm := (mul_le_mul_of_nonneg_left (incident_secondMoment h.localLaw hk hb)
    (show 0 ≤ Real.exp (-6*β) * β by positivity)).trans le
  rw [show -78*β = -6*β + -72*β by ring,Real.exp_add]
  linarith only [hm]

/-- The factor 1/2 is specific to the real part of a character with
zero second complex moment. -/
theorem traceVariance_three : traceVariance 3 = 1/18 := by
  let Z (g : Color 3) := g.val.trace
  have hc : Continuous Z := continuous_trace_sub 3
  have hi : Integrable (fun g => Z g ^ 2) (sunHaarProb 3) :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : (∫ g, (Z g ^ 2).re ∂sunHaarProb 3) = 0 := by
    exact (integral_re hi).trans (congrArg Complex.re
      (sunHaarProb_trace_pow_complex_integral_zero 3 2 (by decide)))
  have hn : (∫ g, ‖Z g‖ ^ 2 ∂sunHaarProb 3) = 1 :=
    ClayCore.sunHaarProb_trace_normSq_integral_eq_one 3
  have he (g : Color 3) :
      18 * (traceProbe 3 g * traceProbe 3 g) = ‖Z g‖ ^ 2 + (Z g ^ 2).re := by
    change 18 * ((Z g).re / (↑(3:ℕ) : ℝ) * ((Z g).re / (↑(3:ℕ) : ℝ))) = _
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,Complex.mul_re]
    push_cast
    ring
  apply (eq_div_iff (by norm_num : (18:ℝ) ≠ 0)).mpr
  rw [mul_comm,traceVariance,← integral_const_mul]
  simp_rw [he]
  rw [integral_add (test_integrable (by fun_prop)) (test_integrable (by fun_prop)),hn,hz,add_zero]

theorem DLR.su3_plaquette_lower {ν : ProbabilityMeasure (Config 3)}
    (h : DLR β ν) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    β / 20 ≤ plaquetteMean ν ∧ 26/25 * areaFactor β ^ 2 ≤ plaquetteMean ν := by
  have hu : β ≤ 1/1568 := by
    linarith only [hw,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 393/392)]
  have he : 9/10 ≤ Real.exp (-78*β) :=
    le_trans (by linarith only [hu]) (Real.add_one_le_exp _)
  have hl : β / 20 ≤ plaquetteMean ν := by
    refine le_trans ?_ (h.plaquetteMean_lower (by decide) hb hw)
    rw [traceVariance_three]
    linarith only [mul_le_mul_of_nonneg_right he hb.le]
  refine ⟨hl,le_trans ?_ hl⟩
  have hq : areaFactor β ≤ 867/100 * β := by
    rw [areaFactor,div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hb.le,hb]
  linarith only [pow_le_pow_left₀ (areaFactor_pos hb).le hq 2,
    mul_le_mul_of_nonneg_right hu hb.le,hb]

end YangMills.OS.SpatialGraph.Thermo
