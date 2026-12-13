import YangMills.OS.WilsonGlueballSpectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sharp constants for the plaquette channel

The largest lower prefactor at the critical exponent is the weight
of the atom there. The statement covers continuous edges as well.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)} {ν : Measure ℝ}

theorem massBound_ratio_sharp :
    IsGreatest {d : ℝ | ∃ b : ℝ, 0 < b ∧ b ≤ areaEndpoint ∧
      d = stringTensionBound b / glueballMassBound b}
      (stringTensionBound areaEndpoint / Real.log 2) := by
  refine ⟨⟨areaEndpoint,areaEndpoint_pos,le_rfl,by rw [glueballMassBound_endpoint]⟩,?_⟩
  rintro _ ⟨b,hb,hw,rfl⟩
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hl := glueballMassBound_lower hb hw
  have hc : 0 ≤ stringTensionBound areaEndpoint - Real.log 2 := by
    linarith only [stringTension_lower areaEndpoint_pos le_rfl,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_div_iff₀ (hp.trans_le hl) hp]
  linarith only [mul_le_mul_of_nonneg_right (massBound_comparison hb hw) hp.le,
    mul_le_mul_of_nonneg_left hl hc]

namespace GlueballSpectrum
variable (h : GlueballSpectrum β μ ν)
include h

theorem tension_ratio (hb : 0 < β) (hw : β ≤ areaEndpoint) :
    stringTensionBound β / glueballMass μ ≤ stringTensionBound areaEndpoint / Real.log 2 :=
  (div_le_div_of_nonneg_left (stringTension_pos hb hw).le
    ((Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le h.gap)
    (h.mass_bounds 0).2.1).trans (massBound_ratio_sharp.2 ⟨β,hb,hw,rfl⟩)

theorem edge_weight :
    Tendsto (fun n : ℕ => plaquetteCov μ n / glueballEdge μ ^ n)
      atTop (𝓝 (ν.real {glueballEdge μ})) := by
  letI := h.moments.finite
  have hp := h.edge_bounds.1
  have he (n : ℕ) : plaquetteCov μ n / glueballEdge μ ^ n =
      ∫ x, (x / glueballEdge μ) ^ n ∂ν := by
    simp only [div_pow,integral_div,h.moments.moment]
  simp_rw [he]
  rw [← integral_indicator_one (measurableSet_singleton (glueballEdge μ))]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => by fun_prop) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    obtain ⟨hl,hu⟩ := h.support hx
    rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg hl hp.le) _)]
    exact pow_le_one₀ (div_nonneg hl hp.le) ((div_le_one hp).mpr hu)
  · filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    obtain ⟨hl,hu⟩ := h.support hx
    rcases hu.eq_or_lt with heq|hlt
    · simp [heq,div_self hp.ne']
    rw [Set.indicator_of_notMem (show x ∉ ({glueballEdge μ} : Set ℝ) from hlt.ne)]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hl hp.le) ((div_lt_one hp).mpr hlt)

/-- A positive prefactor at the mass itself exists precisely when the
edge has positive weight. No such weight is postulated. -/
theorem critical_prefactor :
    IsGreatest {c : ℝ | ∀ n : ℕ, c * Real.exp (-glueballMass μ * n) ≤ plaquetteCov μ n}
      (ν.real {glueballEdge μ}) := by
  letI := h.moments.finite
  have he (n : ℕ) : Real.exp (-glueballMass μ * n) = glueballEdge μ ^ n := by
    rw [mul_comm,Real.exp_nat_mul,glueballEdge]
  simp only [he]
  constructor
  · intro n
    rw [← h.moments.moment,← smul_eq_mul,← integral_indicator_const _
      (measurableSet_singleton (glueballEdge μ))]
    refine integral_mono_ae ((integrable_const _).indicator (measurableSet_singleton _))
      (h.moments.integrable (by fun_prop)) ?_
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    by_cases hxe : x = glueballEdge μ
    · simp [hxe]
    rw [Set.indicator_of_notMem (show x ∉ ({glueballEdge μ} : Set ℝ) from hxe)]
    exact pow_nonneg (h.support hx).1 _
  · intro c hc
    exact ge_of_tendsto h.edge_weight (Eventually.of_forall fun n =>
      (le_div_iff₀ (pow_pos h.edge_bounds.1 n)).mpr (hc n))

end GlueballSpectrum
end YangMills.OS.SpatialGraph.Thermo
