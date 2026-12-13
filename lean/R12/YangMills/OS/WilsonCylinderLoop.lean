import YangMills.OS.WilsonCylinderTransfer

/-!
# A propagating physical Wilson loop

The spatial winding loop has Haar mean zero for k ≥ 2. Its unnormalized
trace is quadratic in the real entry features of the two links. Consequently
its second Taylor coefficient cannot vanish, by strict positivity of its
Haar square integral. The projected transfer has strictly positive norm.
-/

noncomputable section
namespace YangMills.OS.WilsonCylinder
open MeasureTheory Slice
open scoped RealInnerProductSpace
variable {k : ℕ} [NeZero k]

def winding (k : ℕ) [NeZero k] : C(Links k, ℝ) :=
  ⟨fun x => fundamentalObservable k (x.1 * x.2),
    (Complex.continuous_re.comp (continuous_trace_sub k)).comp
      (continuous_fst.mul continuous_snd)⟩

theorem winding_physical (k : ℕ) [NeZero k] : winding k ∈ physical k := by
  intro a x
  change fundamentalObservable k (a.1 * x.1 * a.2⁻¹ * (a.2 * x.2 * a.1⁻¹)) = _
  rw [show a.1 * x.1 * a.2⁻¹ * (a.2 * x.2 * a.1⁻¹) = a.1 * (x.1*x.2*a.1⁻¹) by group]
  change (a.1.val * (x.1*x.2*a.1⁻¹).val).trace.re = _
  rw [Matrix.trace_mul_comm]
  change fundamentalObservable k (x.1*x.2*a.1⁻¹*a.1) = _
  rw [inv_mul_cancel_right]
  rfl

def loopState (k : ℕ) [NeZero k] : Hilbert k :=
  state (linksHaar k) (physical k) ⟨winding k, winding_physical k⟩

theorem loop_centered (hk : 2 ≤ k) : ⟪vacuum k, loopState k⟫ = 0 := by
  rw [vacuum, loopState, state_inner]
  simp only [ContinuousMap.one_apply, one_mul]
  rw [integral_prod _ (test_integrable (winding k).continuous)]
  change (∫ x, ∫ y, fundamentalObservable k (x*y) ∂sunHaarProb k ∂sunHaarProb k) = _
  simp_rw [integral_mul_left_eq_self (fundamentalObservable k),
    fundamentalObservable_mean_zero k hk, integral_zero]

theorem winding_sq_pos (k : ℕ) [NeZero k] :
    0 < ∫ x, winding k x * winding k x ∂linksHaar k := by
  letI : Measure.IsHaarMeasure (sunHaarProb k) := by unfold sunHaarProb; infer_instance
  have hc := (winding k).continuous.mul (winding k).continuous
  apply integral_pos_of_integrable_nonneg_nonzero (x := 1) hc (test_integrable hc)
    (fun x => mul_self_nonneg _)
  have he : winding k 1 = k := by
    change fundamentalObservable k (1 * 1) = _
    rw [one_mul]
    exact sunHaarProb_trace_re_nontrivial k
  rw [Pi.mul_apply, he]
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  positivity

theorem winding_expansion (x : Links k) :
    winding k x = ∑ i : Fin k, ∑ j : Fin k,
      (feature (Sum.inl (i,j,true)) x * feature (Sum.inr (j,i,true)) x -
       feature (Sum.inl (i,j,false)) x * feature (Sum.inr (j,i,false)) x) := by
  change (x.1.val * x.2.val).trace.re = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  rfl

theorem winding_positive {β : ℝ} (hb : 0 < β) (k : ℕ) [NeZero k] :
    0 < pair (linksHaar k) (winding k) (winding k) (weight k β) := by
  by_contra! hz
  have hm := moment_two_zero (linksHaar k) feature
    (show 0 < β / k by exact div_pos hb (by exact_mod_cast NeZero.pos k)) (winding k) hz
  have hi (i j : Index k) :
      Integrable (fun x => winding k x * feature i x * feature j x) (linksHaar k) :=
    test_integrable (by fun_prop)
  apply (winding_sq_pos k).ne'
  have he : (fun x => winding k x * winding k x) = fun x =>
      ∑ i : Fin k, ∑ j : Fin k,
        (winding k x * feature (Sum.inl (i,j,true)) x * feature (Sum.inr (j,i,true)) x -
         winding k x * feature (Sum.inl (i,j,false)) x * feature (Sum.inr (j,i,false)) x) := by
    funext x
    conv_lhs => rhs; rw [winding_expansion]
    simp only [Finset.mul_sum, mul_sub, mul_assoc]
  rw [he, integral_finset_sum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_finset_sum]
    · apply Finset.sum_eq_zero
      intro j _
      rw [integral_sub (hi _ _) (hi _ _), hm, hm, sub_zero]
    · exact fun j _ => (hi _ _).sub (hi _ _)
  · exact fun i _ => integrable_finset_sum _ fun j _ => (hi _ _).sub (hi _ _)

theorem loop_propagates {β : ℝ} (hb : 0 < β) (k : ℕ) [NeZero k] :
    0 < ⟪loopState k, transfer k β (loopState k)⟫ := by
  unfold loopState transfer
  rw [(law k β).matrix_element, transition, map_smul, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (mass_pos k β)) (winding_positive hb k)

theorem projected_norm_pos {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {Ω v : H} (ho : ⟪Ω,v⟫ = 0) (hp : 0 < ⟪v,T v⟫) :
    0 < ‖projectedTransfer T Ω‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hz := DFunLike.congr_fun he v
  rw [projectedTransfer_apply, ho, zero_smul, sub_zero, ContinuousLinearMap.zero_apply] at hz
  rw [hz, inner_zero_right] at hp
  exact lt_irrefl _ hp

/-- Both inequalities are strict for all positive couplings and at least
two colors. The witness is a gauge invariant function involving both links. -/
theorem sun_cylinder_strict_gap (hk : 2 ≤ k) {β : ℝ} (hb : 0 < β) :
    VacuumTransfer (transfer k β) (vacuum k) ∧ (transfer k β).IsPositive ∧
    ⟪vacuum k, loopState k⟫ = 0 ∧ 0 < ⟪loopState k, transfer k β (loopState k)⟫ ∧
    0 < ‖projectedTransfer (transfer k β) (vacuum k)‖ ∧
    ‖projectedTransfer (transfer k β) (vacuum k)‖ ≤ 1 - Real.exp (-4*β) ∧
    1 - Real.exp (-4*β) < 1 := by
  obtain ⟨ht,hp,hu,hl⟩ := sun_cylinder_transfer_gap k hb.le
  refine ⟨ht,hp,loop_centered hk,loop_propagates hb k,?_,hu,hl⟩
  exact projected_norm_pos (transfer k β) (loop_centered hk) (loop_propagates hb k)

end YangMills.OS.WilsonCylinder
