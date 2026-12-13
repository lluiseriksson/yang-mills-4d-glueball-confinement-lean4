import YangMills.OS.WilsonTemporalConvexity

/-!
# All alternating time differences

The sharp exponential envelope bounds translation on *each shifted*
reflected form. Subtracting a translate therefore preserves reflection
positivity. Iteration includes the ordinary second difference and gives
a quantitative strict inequality for every order at positive width.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 4096

/-- Apply f(t) ↦ a f(t) - f(t+1) repeatedly. At a = 1 these are the
usual forward differences multiplied by the alternating sign. -/
def timeDifference (a : ℝ) (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, t => u t
  | m+1, t => a * timeDifference a u m t - timeDifference a u m (t+1)

namespace Hankel

theorem reflected_sub_shift (D : Data) {r a C : ℝ} (hr : 0 < r) (ha : r ≤ a)
    (hC : 0 ≤ C) (hc : ∀ n, |D.cov n| ≤ C * r ^ n) :
    HankelPositive (fun t => a * D.cov t - D.cov (t+1)) := by
  intro x
  let v : Test D := x
  have h : ⟪advance D 1 v,v⟫ ≤ a * ⟪v,v⟫ := by
    rw [real_inner_self_eq_norm_sq,sq,← mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((advance_bound D hr hC hc v).trans
        (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (norm_nonneg _))
  change (Finsupp.mapDomain (· + 1) x).sum (fun i b =>
    x.sum fun j c => b * c * D.cov (i+j)) ≤
    a * x.sum (fun i b => x.sum fun j c => b * c * D.cov (i+j)) at h
  rw [Finsupp.sum_mapDomain_index_inj (f := fun i : ℕ => i+1)
    (fun _ _ e => Nat.add_right_cancel e)] at h
  simp only [Finsupp.sum,mul_sub,Finset.sum_sub_distrib,mul_left_comm _ a,← Finset.mul_sum]
  simpa only [Finsupp.sum,Nat.add_right_comm _ 1] using sub_nonneg.mpr h

theorem difference_bounds {u : ℕ → ℝ} {r a : ℝ} (hr : 0 < r) (ha : r ≤ a) (ha' : a ≤ 1)
    (hc : ∀ n, |u n| ≤ r ^ n) (hp : ∀ n, HankelPositive (fun t => u (t+n))) (m n : ℕ) :
    HankelPositive (fun t => timeDifference a u m (t+n)) ∧
    (a-r)^m * u n ≤ timeDifference a u m n ∧ timeDifference a u m n ≤ u n := by
  have nonneg {v : ℕ → ℝ} (h : HankelPositive v) : 0 ≤ v 0 := by
    simpa using h (Finsupp.single 0 1)
  induction m generalizing n with
  | zero => simp [timeDifference,hp]
  | succ m ih =>
    let D : Data := ⟨fun t => timeDifference a u m (t+n),(ih n).1⟩
    have env (t : ℕ) : |D.cov t| ≤ r ^ n * r ^ t := by
      have ht : 0 ≤ timeDifference a u m (t+n) := by
        simpa only [zero_add] using nonneg (ih (t+n)).1
      rw [abs_of_nonneg (show 0 ≤ D.cov t from ht),← pow_add,Nat.add_comm n t]
      exact (ih (t+n)).2.2.trans ((le_abs_self _).trans (hc _))
    have refl {b : ℝ} (hb : r ≤ b) :
        HankelPositive (fun t => b * timeDifference a u m (t+n) -
          timeDifference a u m (t+n+1)) := by
      simpa only [D,Nat.add_right_comm _ 1] using
        reflected_sub_shift D hr hb (pow_pos hr n).le env
    refine ⟨refl ha,?_,?_⟩
    · have hstep := nonneg (refl le_rfl)
      simp only [zero_add] at hstep
      rw [timeDifference,pow_succ',mul_assoc]
      refine (mul_le_mul_of_nonneg_left (ih n).2.1 (sub_nonneg.mpr ha)).trans ?_
      linarith only [hstep]
    · have hn := nonneg (ih n).1
      have hs := nonneg (ih (n+1)).1
      simp only [zero_add] at hn hs
      rw [timeDifference]
      exact (sub_le_self _ hs).trans ((mul_le_of_le_one_left hn ha').trans (ih n).2.2)

end Hankel

namespace SpatialGraph.Thermo.DLR
open TwoSided
open scoped WilsonCylinder
variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}
variable (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
include h hk hb hw

theorem staticLoop_differences (R m T : ℕ) :
    let u := fun t => (staticLoop μ R t).re
    HankelPositive (fun t => timeDifference 1 u m (t+T)) ∧
    (1 - Real.exp (-staticPotential μ R))^m * u T ≤ timeDifference 1 u m T ∧
    timeDifference 1 u m T ≤ u T := by
  have hp := (mul_nonneg (stringTension_pos hb hw).le (Nat.cast_nonneg R)).trans
    (h.staticPotential_lower hk hb hw R)
  exact Hankel.difference_bounds (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
    le_rfl (h.staticLoop_spectral_bound hk hb hw R) (h.staticLoop_reflection hk hb hw R) m T

theorem staticLoop_difference_pos {R : ℕ} (hr : 0 < R) (m T : ℕ) :
    0 < timeDifference 1 (fun t => (staticLoop μ R t).re) m T :=
  lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (h.staticPotential_pos hk hb hw hr)))) m)
    (h.staticLoop_pos hk hb hw R T)) (h.staticLoop_differences hk hb hw R m T).2.1

theorem staticLoop_strictConvex {R : ℕ} (hr : 0 < R) (T : ℕ) :
    2 * (staticLoop μ R (T+1)).re < (staticLoop μ R T).re + (staticLoop μ R (T+2)).re := by
  have h2 := h.staticLoop_difference_pos hk hb hw hr 2 T
  simp only [timeDifference,one_mul] at h2
  linarith only [h2]

end SpatialGraph.Thermo.DLR
end YangMills.OS
