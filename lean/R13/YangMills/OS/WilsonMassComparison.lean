import YangMills.OS.WilsonPlaquetteBound
import YangMills.OS.WilsonStringTension

/-!
# Comparing the strong-coupling mass and string tension estimates

The loss between the two explicit lower bounds is largest at the
included endpoint. A separate estimate uses the plaquette lower bound
to control the actual string tension.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

def glueballMassBound (β : ℝ) := -Real.log (clusterRate 49 β)

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

theorem clusterRate_endpoint : clusterRate 49 areaEndpoint = 1/2 := by
  rw [clusterRate,areaEndpoint,mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
    Real.exp_log (by norm_num)]
  norm_num

theorem glueballMassBound_endpoint : glueballMassBound areaEndpoint = Real.log 2 := by
  rw [glueballMassBound,clusterRate_endpoint,one_div,Real.log_inv,neg_neg]

theorem glueballMassBound_lower (hb : 0 < β) (hw : β ≤ areaEndpoint) :
    Real.log 2 ≤ glueballMassBound β := by
  rw [← glueballMassBound_endpoint,glueballMassBound,glueballMassBound,neg_le_neg_iff,
    clusterRate_endpoint]
  exact Real.log_le_log (clusterRate_pos (by decide) hb)
    (clusterRate_le_half (by decide) (window_49.symm ▸ hw))

/-- The chord from 0 to the endpoint bounds the unrounded cluster factor. -/
theorem clusterRate_chord (hb : 0 < β) (hw : β ≤ areaEndpoint) :
    clusterRate 49 β ≤ β / areaEndpoint * (1/2) := by
  let t := β / areaEndpoint
  have ht : 0 ≤ t := div_nonneg hb.le areaEndpoint_pos.le
  have hu : t ≤ 1 := (div_le_one areaEndpoint_pos).mpr hw
  have he := convexOn_exp.2 (Set.mem_univ (4 * areaEndpoint)) (Set.mem_univ 0)
    ht (sub_nonneg.mpr hu) (by ring)
  have heq : t * (4 * areaEndpoint) = 4 * β := by
    rw [mul_left_comm,show t * areaEndpoint = β from div_mul_cancel₀ _ areaEndpoint_pos.ne']
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,heq] at he
  rw [← clusterRate_endpoint]
  change clusterRate 49 β ≤ t * clusterRate 49 areaEndpoint
  norm_num only [clusterRate,Nat.cast_ofNat]
  linarith only [he]

theorem massBound_comparison (hb : 0 < β) (hw : β ≤ areaEndpoint) :
    stringTensionBound β - glueballMassBound β ≤
      stringTensionBound areaEndpoint - Real.log 2 := by
  have ht := Real.log_le_log (clusterRate_pos (by decide) hb) (clusterRate_chord hb hw)
  rw [Real.log_mul (div_pos hb areaEndpoint_pos).ne' (by norm_num),
    Real.log_div hb.ne' areaEndpoint_pos.ne',one_div,Real.log_inv] at ht
  have he {t : ℝ} (h : 0 < t) : stringTensionBound t =
      -(Real.log 6 + Real.log t - Real.log (Real.log 2)) := by
    rw [stringTensionBound,areaFactor,Real.log_div (by positivity)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',Real.log_mul (by norm_num) h.ne']
  rw [he hb,he areaEndpoint_pos,glueballMassBound]
  linarith only [ht]

/-- Sharpness here concerns the two computable functions of β. -/
theorem massBound_comparison_sharp :
    IsGreatest {d : ℝ | ∃ b : ℝ, 0 < b ∧ b ≤ areaEndpoint ∧
      d = stringTensionBound b - glueballMassBound b}
      (stringTensionBound areaEndpoint - Real.log 2) := by
  refine ⟨⟨areaEndpoint,areaEndpoint_pos,le_rfl,by rw [glueballMassBound_endpoint]⟩,?_⟩
  rintro _ ⟨b,hb,hw,rfl⟩
  exact massBound_comparison hb hw

/-- Uniform in the coupling, at fixed color count. -/
def tensionLoss (k : ℕ) [NeZero k] :=
  -Real.log (Real.exp (-78 * areaEndpoint) * areaEndpoint * traceVariance k) - Real.log 2

theorem DLR.tension_sub_massBound (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ areaEndpoint) :
    stringTension μ - glueballMassBound β ≤ tensionLoss k := by
  have hv := traceVariance_pos k
  have he := areaEndpoint_pos
  have ht := Real.log_le_log (clusterRate_pos (by decide) hb) (clusterRate_chord hb hw)
  rw [Real.log_mul (div_pos hb he).ne' (by norm_num),Real.log_div hb.ne' he.ne',
    one_div,Real.log_inv] at ht
  have hp := Real.log_le_log (by positivity) (h.plaquetteMean_lower hk hb hw)
  rw [Real.log_mul (by positivity) hv.ne',Real.log_mul (Real.exp_pos _).ne' hb.ne',
    Real.log_exp] at hp
  rw [glueballMassBound,tensionLoss,Real.log_mul (by positivity) hv.ne',
    Real.log_mul (Real.exp_pos _).ne' he.ne',Real.log_exp]
  linarith only [hp,ht,hw,(h.stringTension_bounds hk hb hw).2]

theorem DLR.su3_tension_sub_massBound {ν : ProbabilityMeasure (Config 3)}
    (h : DLR β ν) (hb : 0 < β) (hw : β ≤ areaEndpoint) :
    stringTension ν - glueballMassBound β ≤ 14 * Real.log 2 := by
  have he' : Real.exp (4*β) ≤ 393/392 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    unfold areaEndpoint at hw
    linarith
  have hlin := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(4*β)))
    (Real.exp_pos (4*β)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hlin
  have hratio : clusterRate 49 β ≤ plaquetteMean ν * 2 ^ 14 := by
    norm_num only [clusterRate,Nat.cast_ofNat]
    linarith only [hlin,mul_le_mul_of_nonneg_right he' hb.le,
      (h.su3_plaquette_lower hb hw).1,hb]
  have hl := Real.log_le_log (clusterRate_pos (by decide) hb) hratio
  rw [Real.log_mul (h.plaquetteMean_pos (by decide) hb hw).ne' (by norm_num),Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  rw [glueballMassBound]
  linarith only [hl,(h.stringTension_bounds (by decide) hb hw).2]

end YangMills.OS.SpatialGraph.Thermo
