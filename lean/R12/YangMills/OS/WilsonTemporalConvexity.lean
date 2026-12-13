import YangMills.OS.WilsonTemporalReflection

/-!
# From temporal reflection to the effective potential

Use two reflected translates separated by any number of steps. For the
adjacent ratio, keep the forward orientation w(R,T+1) / w(R,T) throughout.
-/

noncomputable section
namespace YangMills.OS
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 4096

/-- Two arbitrary translates in a reflected form. The two estimates
come from Cauchy-Schwarz and the norm of the difference, respectively. -/
theorem HankelPositive.midpoint {u : ℕ → ℝ} (h : HankelPositive u) (d : ℕ) :
    u d ^ 2 ≤ u 0 * u (d+d) ∧ 2 * u d ≤ u 0 + u (d+d) := by
  let D : Hankel.Data := ⟨u,h⟩
  let v (i : ℕ) : Hankel.Test D := Finsupp.single i 1
  have pair (i j : ℕ) : ⟪v i,v j⟫ = u (i+j) := by
    rw [show ⟪v i,v j⟫ = 1 * 1 * D.cov (i+j) from Hankel.inner_single D i j 1 1,
      one_mul,one_mul]
  constructor
  · have hc := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (v 0) (v d)) 2
    rwa [Real.norm_eq_abs,sq_abs,mul_pow,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,pair,pair,pair,zero_add,zero_add] at hc
  · have hc := sq_nonneg ‖v 0 - v d‖
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      pair,pair,pair,pair,zero_add,zero_add,Nat.add_zero] at hc
    linarith

namespace SpatialGraph.Thermo
open TwoSided
open scoped WilsonCylinder
variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

/-- The forward ratio is defined even at time zero. -/
def timeRatio (μ : ProbabilityMeasure (Config k)) (R T : ℕ) :=
  (staticLoop μ R (T+1)).re / (staticLoop μ R T).re

namespace DLR
variable (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
include h hk hb hw

theorem staticLoop_midpoint (R T d : ℕ) :
    (staticLoop μ R (T+d)).re ^ 2 ≤ (staticLoop μ R T).re * (staticLoop μ R (T+d+d)).re ∧
    2 * (staticLoop μ R (T+d)).re ≤ (staticLoop μ R T).re + (staticLoop μ R (T+d+d)).re := by
  simpa only [zero_add,Nat.add_comm d T,show d+d+T = T+d+d by omega] using
    (h.staticLoop_reflection hk hb hw R T).midpoint d

theorem staticLoop_convex (R : ℕ) :
    Monotone (fun T => (staticLoop μ R (T+1)).re - (staticLoop μ R T).re) := by
  apply monotone_nat_of_le_succ
  intro T
  dsimp only
  linarith only [(h.staticLoop_midpoint hk hb hw R T 1).2]

theorem timeRatio_pos (R T : ℕ) : 0 < timeRatio μ R T :=
  div_pos (h.staticLoop_pos hk hb hw _ _) (h.staticLoop_pos hk hb hw _ _)

theorem timeRatio_monotone (R : ℕ) : Monotone (timeRatio μ R) := by
  apply monotone_nat_of_le_succ
  intro T
  rw [timeRatio,timeRatio,div_le_div_iff₀ (h.staticLoop_pos hk hb hw _ _)
    (h.staticLoop_pos hk hb hw _ _),← sq,mul_comm _ (staticLoop μ R T).re]
  exact (h.staticLoop_midpoint hk hb hw R T 1).1

theorem effectivePotential_forward (R T : ℕ) :
    effectivePotential μ R T = -Real.log (timeRatio μ R T) := by
  rw [effectivePotential,h.norm_staticLoop hk hb hw,h.norm_staticLoop hk hb hw,
    ← Real.log_inv,timeRatio,inv_div]

theorem effectivePotential_antitone (R : ℕ) : Antitone (effectivePotential μ R) := by
  intro s t hst
  rw [h.effectivePotential_forward hk hb hw,h.effectivePotential_forward hk hb hw]
  exact neg_le_neg (Real.log_le_log (h.timeRatio_pos hk hb hw _ _)
    (h.timeRatio_monotone hk hb hw R hst))

theorem timeRatio_exp (R T : ℕ) :
    timeRatio μ R T = Real.exp (-effectivePotential μ R T) := by
  rw [h.effectivePotential_forward hk hb hw,neg_neg,Real.exp_log (h.timeRatio_pos hk hb hw _ _)]

theorem timeRatio_limit (R : ℕ) :
    Tendsto (timeRatio μ R) atTop (𝓝 (Real.exp (-staticPotential μ R))) :=
  (h.effectivePotential_limit hk hb hw R).neg.rexp.congr'
    (Eventually.of_forall fun T => (h.timeRatio_exp hk hb hw R T).symm)

theorem timeRatio_le (R T : ℕ) :
    timeRatio μ R T ≤ Real.exp (-staticPotential μ R) := by
  rw [h.timeRatio_exp hk hb hw,Real.exp_le_exp,neg_le_neg_iff]
  exact h.effectivePotential_lower hk hb hw R T

theorem staticLoop_strictAnti {R : ℕ} (hr : 0 < R) :
    StrictAnti (fun T => (staticLoop μ R T).re) := by
  apply strictAnti_nat_of_succ_lt
  intro T
  have hl := (h.timeRatio_le hk hb hw R T).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (h.staticPotential_pos hk hb hw hr)))
  exact (div_lt_one (h.staticLoop_pos hk hb hw _ _)).mp hl

/-- The R11 liminf agrees with the ordinary real limit on the actual
positive real parts, and with the limit of adjacent forward estimates. -/
theorem staticPotential_real (R : ℕ) :
    stringTensionBound β * R ≤ staticPotential μ R ∧
    Tendsto (fun T : ℕ => -(1 / (T : ℝ)) * Real.log (staticLoop μ R T).re)
      atTop (𝓝 (staticPotential μ R)) ∧
    Tendsto (fun T => -Real.log (timeRatio μ R T)) atTop (𝓝 (staticPotential μ R)) := by
  refine ⟨h.staticPotential_lower hk hb hw R,?_,?_⟩
  · refine (h.staticPotential_limit hk hb hw R).congr' (Eventually.of_forall fun T => ?_)
    rw [finitePotential_eq,h.norm_staticLoop hk hb hw]
  · exact (h.effectivePotential_limit hk hb hw R).congr'
      (Eventually.of_forall fun T => h.effectivePotential_forward hk hb hw R T)

/-- A unit-prefactor bound with the actual asymptotic rate. -/
theorem staticLoop_spectral_bound (R T : ℕ) :
    |(staticLoop μ R T).re| ≤ Real.exp (-staticPotential μ R) ^ T := by
  rw [abs_of_pos (h.staticLoop_pos hk hb hw _ _)]
  induction T with
  | zero => simp [staticLoop_zero]
  | succ T ih =>
    rw [pow_succ']
    exact ((div_le_iff₀ (h.staticLoop_pos hk hb hw R T)).mp
      (h.timeRatio_le hk hb hw R T)).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

end DLR
end SpatialGraph.Thermo
end YangMills.OS
