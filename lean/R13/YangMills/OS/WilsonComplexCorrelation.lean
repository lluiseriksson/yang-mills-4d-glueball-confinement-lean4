import YangMills.OS.WilsonSiteAction

/-! # Complex Wilson correlations as four real correlations -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k]

def realPart (F : C(Config k,ℂ)) : C(Config k,ℝ) :=
  ⟨fun w => (F w).re, by fun_prop⟩

def imagPart (F : C(Config k,ℂ)) : C(Config k,ℝ) :=
  ⟨fun w => (F w).im, by fun_prop⟩

def meanℂ (μ : ProbabilityMeasure (Config k)) (F : Config k → ℂ) :=
  ∫ w, F w ∂(μ : Measure _)

theorem meanℂ_re (μ : ProbabilityMeasure (Config k)) {F : Config k → ℂ} (hf : Continuous F) :
    (meanℂ μ F).re = expect μ (fun w => (F w).re) :=
  (integral_re (μ := (μ : Measure (Config k))) (𝕜 := ℂ) (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

theorem meanℂ_im (μ : ProbabilityMeasure (Config k)) {F : Config k → ℂ} (hf : Continuous F) :
    (meanℂ μ F).im = expect μ (fun w => (F w).im) :=
  (integral_im (μ := (μ : Measure (Config k))) (𝕜 := ℂ) (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

def covariance (μ : ProbabilityMeasure (Config k)) (f g : C(Config k,ℝ)) (z : Point) :=
  expect μ (fun w => f w * g (spacetimeShift z w)) - expect μ f * expect μ g

def covarianceℂ (μ : ProbabilityMeasure (Config k)) (F G : C(Config k,ℂ)) (z : Point) :=
  meanℂ μ (fun w => F w * G (spacetimeShift z w)) - meanℂ μ F * meanℂ μ G

theorem covarianceℂ_re (μ : ProbabilityMeasure (Config k)) (F G : C(Config k,ℂ)) (z : Point) :
    (covarianceℂ μ F G z).re = covariance μ (realPart F) (realPart G) z -
      covariance μ (imagPart F) (imagPart G) z := by
  rw [covarianceℂ,Complex.sub_re,Complex.mul_re,meanℂ_re μ (by fun_prop),
    meanℂ_re μ F.continuous,meanℂ_re μ G.continuous,meanℂ_im μ F.continuous,meanℂ_im μ G.continuous]
  simp only [covariance,expect,Complex.mul_re,realPart,imagPart,ContinuousMap.coe_mk]
  rw [integral_sub (test_integrable (by fun_prop)) (test_integrable (by fun_prop))]
  ring

theorem covarianceℂ_im (μ : ProbabilityMeasure (Config k)) (F G : C(Config k,ℂ)) (z : Point) :
    (covarianceℂ μ F G z).im = covariance μ (realPart F) (imagPart G) z +
      covariance μ (imagPart F) (realPart G) z := by
  rw [covarianceℂ,Complex.sub_im,Complex.mul_im,meanℂ_im μ (by fun_prop),
    meanℂ_re μ F.continuous,meanℂ_re μ G.continuous,meanℂ_im μ F.continuous,meanℂ_im μ G.continuous]
  simp only [covariance,expect,Complex.mul_im,realPart,imagPart,ContinuousMap.coe_mk]
  rw [integral_add (test_integrable (by fun_prop)) (test_integrable (by fun_prop))]
  ring

end YangMills.OS.SpatialGraph.Thermo
