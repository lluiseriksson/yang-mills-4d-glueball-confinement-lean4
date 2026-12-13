import YangMills.OS.OSVectorMeasure

/-! # The energy measure also gives the continuous OS interpolation -/

noncomputable section
namespace YangMills.OS
open MeasureTheory
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 600000

variable {A : Type*} [AddCommGroup A] [Module ℂ A] (D : OSData A)

theorem osTransfer_cfc_power (t : NNReal) :
    cfc (fun x : ℝ => (max x 0) ^ (t : ℝ)) (osTransfer D 1) = osTransfer D t := by
  rcases eq_or_lt_of_le t.2 with ht|ht
  · have he : t = 0 := NNReal.eq ht.symm
    rw [he,osTransfer_zero,NNReal.coe_zero]
    simp only [Real.rpow_zero]
    exact cfc_const_one ℝ _ (osTransfer_isSelfAdjoint D 1)
  have he := osHolomorphicSemigroup_eq_osTransfer D t ht
  rw [Real.toNNReal_coe] at he
  rw [← he,osHolomorphicSemigroup,cfc_real_eq_complex _ (osTransfer_isSelfAdjoint D 1)]
  refine cfc_congr fun z _ => ?_
  exact (Complex.ofReal_cpow (le_max_right z.re 0) (t : ℝ)).trans
    (cpowKernelC_eq_max (Complex.ofReal_ne_zero.mpr ht.ne') z).symm

/-- The formula includes t = 0. No inverse or positive lower bound on
the transfer is needed. -/
theorem VectorMeasure.laplace {v : OSHilbert D.B} {ν : Measure ℝ}
    (h : VectorMeasure (osTransfer D 1) v ν) (t : NNReal) :
    ⟪v,osTransfer D t v⟫_ℂ =
      ((∫ E, Real.exp (-E * (t : ℝ)) ∂ν.map (fun x => -Real.log x) : ℝ) : ℂ) := by
  have hn : ∀ᵐ x ∂ν, x ≠ 0 := by
    simpa [ae_iff] using h.zero_atom (osTransfer_nonneg D 1) (osTransfer_denseRange D 1)
  have he : (∫ E, Real.exp (-E * (t : ℝ)) ∂ν.map (fun x => -Real.log x)) =
      (⟪v,osTransfer D t v⟫_ℂ).re := by
    rw [integral_map Real.measurable_log.neg.aemeasurable (by fun_prop),
      ← osTransfer_cfc_power D t,← h.integral (fun x => (max x 0) ^ (t : ℝ))
        ((Real.continuous_rpow_const t.2).comp (continuous_id.max continuous_const))]
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae (μ := ν),hn] with x hx hne
    have hp := osTransfer_spectrum_nonneg D 1 x (h.supported hx)
    simp only [neg_neg,max_eq_left hp,Real.rpow_def_of_pos (lt_of_le_of_ne hp (Ne.symm hne))]
  rw [he,eq_comm,← Complex.conj_eq_iff_re,inner_conj_symm,osTransfer_inner_symm]

end YangMills.OS
