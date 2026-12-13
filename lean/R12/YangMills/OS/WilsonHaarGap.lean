import YangMills.OS.PlaquetteHaar
import YangMills.OS.WilsonPlaquetteGap

/-!
# An inhabited Wilson sector at zero coupling

For the normalized real trace and at least two colors the exact limiting
covariance is supported at zero time. The variance is strictly positive.
Thus the OS quotient has a nonzero centered vector even though translation
annihilates it. No positive-coupling reflection positivity is inferred.
-/

noncomputable section
namespace YangMills.OS

open MeasureTheory GaugeConfig RG Filter Topology
open scoped RealInnerProductSpace

variable {d k : ℕ} [NeZero d] [NeZero k]

theorem traceProbe_cyclic (a b : Color k) : traceProbe k (a*b) = traceProbe k (b*a) := by
  change (a.val * b.val).trace.re / k = (b.val * a.val).trace.re / k
  rw [Matrix.trace_mul_comm]

def traceVariance (k : ℕ) [NeZero k] : ℝ :=
  ∫ g, traceProbe k g * traceProbe k g ∂(sunHaarProb k)

theorem traceVariance_pos (k : ℕ) [NeZero k] : 0 < traceVariance k := by
  letI : Measure.IsHaarMeasure (sunHaarProb k) := by unfold sunHaarProb; infer_instance
  have h := (traceProbe_continuous k).mul (traceProbe_continuous k)
  have he : traceProbe k 1 = 1 := by
    unfold traceProbe fundamentalObservable
    rw [sunHaarProb_trace_re_nontrivial, div_self (by exact_mod_cast NeZero.ne k)]
  apply integral_pos_of_integrable_nonneg_nonzero (x := 1) h
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun g => mul_self_nonneg _)
  simp [he]

/-- Reflection positivity here is a computation on the actual limiting covariance. -/
def haarData (k : ℕ) [NeZero k] : Hankel.Data where
  cov t := if t = 0 then traceVariance k else 0
  rp := by
    intro x
    unfold Finsupp.sum
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    dsimp only
    by_cases h : i + j = 0
    · rw [if_pos h, show j = i by omega]
      exact mul_nonneg (mul_self_nonneg _) (traceVariance_pos k).le
    · rw [if_neg h, mul_zero]

variable (hd : 2 ≤ d)

/-- An exact finite-volume calculation before wraparound. The translated first
link affects the origin plaquette alone, including at separation one. -/
theorem axisCov_zero (hk : 2 ≤ k) {n t : ℕ} (hn : 0 < n) (ht : t ≤ n) :
    axisCov hd 0 (traceProbe k) n t = (haarData k).cov t := by
  let p := canonicalPlaquette d (n+1) hd 0
  let q := canonicalPlaquette d (n+1) hd t
  let μ := sunHaarProb k
  let ν := gaugeMeasureFrom (d := d) (N := n+1) μ
  let f := traceProbe k
  have hp := finBox_shift_ne (N := n+1) (by omega) p.site p.dir2
  have hm := (traceProbe_continuous k).measurable
  have mean : (∫ g, f g ∂μ) = 0 := by
    unfold f traceProbe μ
    rw [integral_div, fundamentalObservable_mean_zero k hk, zero_div]
  have first : (∫ A, f (plaquetteHolonomy A p) ∂ν) = 0 := by
    have h := integral_plaquette_mul μ p hp hm traceProbe_bound traceProbe_cyclic
      (W := fun _ => 1) measurable_const (by simp) (by intros; rfl)
    rw [mean, zero_mul] at h
    simpa only [mul_one] using h
  have eq : wilsonGibbsMeasure (d := d) (N := n+1) k 0 = ν := by
    unfold wilsonGibbsMeasure gibbsMeasure
    simp only [neg_zero, zero_mul, tilted_const]
    rfl
  rw [axisCov, eq, truncatedPlaquetteCorrelatorOfMeasure, first, zero_mul, sub_zero]
  by_cases ht0 : t = 0
  · subst t
    have h := integral_plaquette_mul μ p hp (hm.mul hm)
      (fun g => (abs_mul _ _).le.trans
        (mul_le_one₀ (traceProbe_bound g) (abs_nonneg _) (traceProbe_bound g)))
      (by intros; rw [traceProbe_cyclic]) (W := fun _ => 1)
      measurable_const (by simp) (by intros; rfl)
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using h
  · have hs : q.site p.dir1 ≠ p.site p.dir1 := by
      intro heq
      have hh := congrArg Fin.val heq
      simp [p, q, canonicalPlaquette, Nat.mod_eq_of_lt (show t < n+1 by omega)] at hh
      omega
    have hd' : p.dir1 ≠ q.dir2 := ne_of_lt p.hlt
    have hshift : q.site.shift q.dir2 ≠ p.site := by
      intro he
      apply hs
      simpa only [FinBox.shift, if_neg hd'] using congrFun he p.dir1
    have hw : Measurable (fun A : GaugeConfig d (n+1) (Color k) =>
        f (plaquetteHolonomy A q)) := hm.comp (measurable_plaquetteHolonomy q)
    have h := integral_plaquette_mul μ p hp hm traceProbe_bound traceProbe_cyclic hw
      (fun _ => traceProbe_bound _) (by
        intro g x
        rw [link_holonomy p g x q hd'.symm hshift]
        have hne : firstLink q ≠ firstLink p := fun e =>
          hs (congrArg (fun z : PosEdge d (n+1) => z.val.source p.dir1) e)
        rw [linkMultiplier, if_neg hne, one_mul])
    rw [mean, zero_mul] at h
    simpa only [haarData, if_neg ht0] using h

theorem trace_axisLimit_zero (hk : 2 ≤ k) :
    AxisLimit hd 0 (traceProbe k) (haarData k).cov := by
  refine ⟨id, strictMono_id, fun t => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (t+1)] with n hn
  exact (axisCov_zero hd hk (n := n) (t := t) (by omega) (by omega)).symm

/-- Every fixed reflected test is positive semidefinite on large enough
tori, proved here for the trace at zero coupling. -/
theorem trace_axisPositive_zero (hk : 2 ≤ k) : AxisPositive hd 0 (traceProbe k) := by
  intro x
  filter_upwards [eventually_ge_atTop (2 * x.support.sup id + 1)] with n hn
  have eq : (x.sum fun i a => x.sum fun j b => a * b * axisCov hd 0 (traceProbe k) n (i+j))
      = x.sum fun i a => x.sum fun j b => a * b * (haarData k).cov (i+j) := by
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' : i ≤ x.support.sup id := Finset.le_sup (f := id) hi
    have hj' : j ≤ x.support.sup id := Finset.le_sup (f := id) hj
    dsimp only
    rw [axisCov_zero hd hk (by omega) (by omega)]
  rw [eq]
  exact (haarData k).rp x

/-- The Wilson witness uses the same clustering-to-transfer theorem as in
the interacting window. Its centered vector survives the quotient. -/
theorem sun_haar_transfer_gap (hk : 2 ≤ k) :
    let D := haarData k
    AxisLimit hd 0 (traceProbe k) D.cov ∧
    ⟪Hankel.vacuum D, Hankel.state D⟫ = 0 ∧ Hankel.state D ≠ 0 ∧
    ∃ T : Hankel.Space D →L[ℝ] Hankel.Space D,
      VacuumTransfer T (Hankel.vacuum D) ∧
      ‖projectedTransfer T (Hankel.vacuum D)‖ ≤ Real.exp (-(1/2)) ∧
      Hankel.RestrictedGap D T (Real.exp (-(1/2))) ∧
      Real.exp (-(1/2)) < 1 ∧
      (∀ n, connCorr T (Hankel.vacuum D) (Hankel.state D) n = D.cov n) ∧
      T (Hankel.state D) = 0 ∧
      (T ^ 2).IsPositive ∧ ‖projectedTransfer (T ^ 2) (Hankel.vacuum D)‖ ≤ Real.exp (-1) := by
  intro D
  obtain ⟨β₀, hpos, hw⟩ := sun_plaquette_transfer_gap hd k
  have hlim := trace_axisLimit_zero hd hk
  obtain ⟨T, hT, hg, hrest, hr, hid, _, hp, hg2⟩ := hw 0 (by simpa using hpos.le)
    (traceProbe k) (traceProbe_continuous k).measurable traceProbe_bound D hlim
  have ho : ⟪Hankel.vacuum D, Hankel.state D⟫ = 0 := by
    change ⟪(1 : ℝ), (0 : ℝ)⟫ + ⟪(0 : Hankel.Sector D), Hankel.source D⟫ = 0
    simp
  refine ⟨hlim, ho, ?_, T, hT, hg, hrest, hr, hid, ?_, hp, hg2⟩
  · intro hz
    have hc : 0 < connCorr T (Hankel.vacuum D) (Hankel.state D) 0 := by
      rw [hid]
      exact traceVariance_pos k
    simp [hz, connCorr] at hc
  · have h2 := hid (2 * 1)
    rw [connCorr, ho, inner_pow_two_mul hT.symm, pow_one, zero_pow (by decide : (2 : ℕ) ≠ 0),
      sub_zero] at h2
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (show ‖T (Hankel.state D)‖ ^ 2 = 0 from h2))

end YangMills.OS
