import Mathlib

/-!
# Recover a mean from a vanishing exponential tilt

The positive-degree terms of exp(log 2) sum to one. This is the
scalar estimate used at each step of the center charge induction.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo.Center
open MeasureTheory NormedSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

theorem tilt_series {F T : X → ℂ} (hf : Continuous F) (ht : Continuous T)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hT : ∀ x, ‖T x‖ ≤ Real.log 2)
    (hz : (∫ x, Complex.exp (T x) * F x ∂ν) = 0)
    {R : ℝ} (hm : ∀ m : ℕ, 0 < m →
      ‖∫ x, T x ^ m * F x ∂ν‖ ≤ Real.log 2 ^ m * R) :
    ‖∫ x, F x ∂ν‖ ≤ R := by
  let f (m : ℕ) (x : X) := T x ^ m / (m.factorial : ℂ) * F x
  let a (m : ℕ) := Real.log 2 ^ m / (m.factorial : ℝ)
  have ha : HasSum a 2 := by
    simpa only [Real.exp_eq_exp_ℝ.symm,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      using expSeries_div_hasSum_exp (Real.log 2)
  have hs : Summable (fun m => ∫ x, ‖f m x‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      ha.summable
    intro m
    have e (x : X) : ‖f m x‖ ≤ a m := by
      simp only [f,a,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
      exact (mul_le_of_le_one_right (by positivity) (hF x)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hT x) m) (by positivity))
    simpa using integral_mono (μ := ν)
      ((show Continuous fun x => ‖f m x‖ by unfold f; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) e
  have he (x : X) : ∑' m, f m x = Complex.exp (T x) * F x := by
    rw [Complex.exp_eq_exp_ℂ]
    exact ((expSeries_div_hasSum_exp (T x)).mul_right _).tsum_eq
  have h := hasSum_integral_of_summable_integral_norm (F := f)
    (fun m => (show Continuous (f m) by unfold f; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hs
  simp_rw [he,hz] at h
  have ht' := (hasSum_nat_add_iff' 1).mpr h
  have ha' := (hasSum_nat_add_iff' 1).mpr (ha.mul_right R)
  have hle := ht'.norm_le_of_bounded ha' (by
    intro n
    have eq (m : ℕ) : (∫ x, f m x ∂ν) = (∫ x, T x ^ m * F x ∂ν) / (m.factorial : ℂ) := by
      simp only [f,div_mul_eq_mul_div]
      exact integral_div _ (fun x => T x ^ m * F x)
    rw [eq,norm_div,Complex.norm_natCast]
    unfold a
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hm _ (Nat.succ_pos _)) (by positivity))
  simpa [f,a,two_mul] using hle

end YangMills.OS.SpatialGraph.Thermo.Center
