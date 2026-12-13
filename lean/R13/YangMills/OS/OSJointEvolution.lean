import YangMills.OS.OSSpatial

/-!
# Joint approximate characters of Euclidean and real-time translations

A single sequence witnessing the joint approximate spectrum of H and V
also works for both time evolutions. The error on a domain vector is at most
the elapsed time times the norm of the energy residual.
-/

noncomputable section
namespace YangMills.OS
open Filter Topology
open scoped InnerProductSpace

variable {A : Type*} [AddCommGroup A] [Module ℂ A] (D : OSData A)
local notation "K" => OSHilbert D.B

/-- Differentiate the orbit multiplied by an integrating factor that is
one at the final time. This covers both signs of real time. -/
private theorem orbit_error (v : osHamDomain D) (E t : ℝ) (c : ℂ) (hc : ‖c‖ = 1)
    (F : ℝ → K →L[ℂ] K) (h0 : F 0 v.val = v.val) (hb : ∀ r x, ‖F r x‖ ≤ ‖x‖)
    {s : Set ℝ} (hs : Convex ℝ s) (ha : 0 ∈ s) (ht : t ∈ s)
    (he : ∀ r ∈ s, ‖Complex.exp (c * ((r : ℂ) - t) * E)‖ ≤ 1)
    (hd : ∀ r ∈ s, HasDerivWithinAt (fun u => F u v.val) (-c • F r (osHam D v)) s r) :
    ‖F t v.val - Complex.exp (-c * (t : ℂ) * E) • v.val‖ ≤
      ‖osHam D v - (E : ℂ) • v.val‖ * ‖t‖ := by
  haveI := osHilbert_isScalarTower D.B
  let w := osHam D v - (E : ℂ) • v.val
  let z (r : ℝ) := Complex.exp (c * ((r : ℂ) - t) * E)
  have h (r : ℝ) (hr : r ∈ s) : HasDerivWithinAt (fun u => z u • F u v.val)
      (z r • (-c • F r w)) s r := by
    have hz : HasDerivAt z (z r * (c * E)) r := by
      simpa only [z, Complex.ofReal_one, mul_one] using
        ((((hasDerivAt_id' r).ofReal_comp.sub_const (t : ℂ)).const_mul c).mul_const (E : ℂ)).cexp
    have hh := hz.hasDerivWithinAt.smul (hd r hr)
    rw [show z r • (-c • F r w) =
        z r • (-c • F r (osHam D v)) + (z r * (c * E)) • F r v.val by
      unfold w
      rw [map_sub, map_smul, smul_sub, smul_sub, neg_smul c ((E : ℂ) • _), smul_neg,
        sub_neg_eq_add, mul_smul, mul_smul]]
    exact hh
  have b (r : ℝ) (hr : r ∈ s) : ‖z r • (-c • F r w)‖ ≤ ‖w‖ := by
    rw [norm_smul, norm_smul, norm_neg, hc, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (he r hr)).trans (hb r w)
  have h' := hs.norm_image_sub_le_of_norm_hasDerivWithin_le h b ha ht
  simpa only [z, sub_self, mul_zero, zero_mul, Complex.exp_zero, one_smul,
    Complex.ofReal_zero, zero_sub, mul_neg, ← neg_mul, h0, sub_zero] using h'

theorem osUnitaryGroup_error (v : osHamDomain D) (E t : ℝ) :
    ‖osUnitaryGroup D t v.val - Complex.exp (-Complex.I * (t : ℂ) * E) • v.val‖ ≤
      ‖osHam D v - (E : ℂ) • v.val‖ * ‖t‖ := by
  refine orbit_error D v E t Complex.I Complex.norm_I
    (fun r => (osUnitaryGroup D r).toLinearIsometry.toContinuousLinearMap)
    (by simp [osUnitaryGroup_zero]) (fun r x => ((osUnitaryGroup D r).norm_map x).le)
    (convex_univ) (Set.mem_univ _) (Set.mem_univ _) (fun r _ => ?_)
    (fun r _ => (osUnitaryGroup_hasDerivAt D v r).hasDerivWithinAt)
  simp [Complex.norm_exp, Complex.mul_re]

theorem osTransfer_error (v : osHamDomain D) {E : ℝ} (hE : 0 ≤ E) (t : NNReal) :
    ‖osTransfer D t v.val - (Real.exp (-(t : ℝ) * E) : ℂ) • v.val‖ ≤
      ‖osHam D v - (E : ℂ) • v.val‖ * ‖(t : ℝ)‖ := by
  have h := orbit_error D v E t 1 norm_one (fun r => osTransfer D r.toNNReal)
    (by simp [osTransfer_zero]) (fun r => norm_osTransfer_apply_le D _)
    (convex_Icc 0 (t : ℝ)) (Set.left_mem_Icc.mpr t.2) (Set.right_mem_Icc.mpr t.2)
  rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul]
  simp only [Real.toNNReal_coe, neg_mul, one_mul] at h
  apply h
  · intro r hr
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hE
  · intro r hr
    rw [neg_smul, one_smul]
    rcases hr.1.eq_or_lt with he | hp
    · subst r
      rw [Real.toNNReal_zero, osTransfer_zero, ContinuousLinearMap.one_apply]
      exact (osHam_hasDerivWithinAt D v).mono Set.Icc_subset_Ici_self
    · rw [← (osTransfer_hasDerivWithinAt_iff D _ _).mp (osHam_hasDerivWithinAt D v) r hp]
      exact (osTransfer_hasDerivAt D v.val hp).hasDerivWithinAt

private theorem joint_error_limit {u : ℕ → osHamDomain D} {E : ℝ} (t : ℝ)
    (F : K → K) (z : ℂ) (V : K ≃ₗᵢ[ℂ] K) (w : ℂ)
    (he : Tendsto (fun n => osHam D (u n) - (E : ℂ) • (u n).val) atTop (𝓝 0))
    (hx : Tendsto (fun n => V (u n).val - w • (u n).val) atTop (𝓝 0))
    (hb : ∀ v : osHamDomain D, ‖F v.val - z • v.val‖ ≤
      ‖osHam D v - (E : ℂ) • v.val‖ * ‖t‖) :
    Tendsto (fun n => V (F (u n).val) - (w*z) • (u n).val) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => F (u n).val - z • (u n).val) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => hb (u n)) ?_)
    simpa only [norm_zero, zero_mul] using he.norm.mul_const ‖t‖
  have hh := ((V.continuous.tendsto 0).comp ht).add (hx.const_smul z)
  simpa only [Function.comp_def, map_zero, smul_zero, add_zero, map_sub, map_smul,
    smul_sub, sub_add_sub_cancel, smul_smul, mul_comm z] using hh

namespace SpatialOSData
variable {d : ℕ} (S : SpatialOSData A d) {χ : AddChar (Lattice d) Circle} {E : ℝ}

theorem joint_nonneg (h : S.JointSpectrum χ E) : 0 ≤ E := by
  obtain ⟨u,hu,he,_⟩ := h
  have h' : -E ≤ 0 := by
    refine ge_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mp he)
      (Eventually.of_forall fun n => ?_)
    have hl := (Complex.re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (u n).val (osHam S.toOSData (u n) - (E : ℂ) • (u n).val))
    rw [hu, one_mul, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_C, hu,
      one_pow, mul_one] at hl
    exact le_trans (by linarith [(osHam_nonneg S.toOSData (u n)).1]) hl
  exact neg_nonpos.mp h'

/-- The same normalized domain vectors approximate the generator, every
Euclidean translation and every real-time translation, with no clustering
hypothesis. -/
theorem joint_evolution (h : S.JointSpectrum χ E) :
    ∃ u : ℕ → osHamDomain S.toOSData, (∀ n, ‖(u n).val‖ = 1) ∧
      Tendsto (fun n => osHam S.toOSData (u n) - (E : ℂ) • (u n).val) atTop (𝓝 0) ∧
      (∀ a (t : NNReal), Tendsto (fun n => S.euclidean (a,t) (u n).val -
        ((χ a : ℂ) * (Real.exp (-(t : ℝ) * E) : ℂ)) • (u n).val) atTop (𝓝 0)) ∧
      ∀ a (t : ℝ), Tendsto (fun n => S.spacetime (a,t) (u n).val -
        ((χ a : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * E)) • (u n).val) atTop (𝓝 0) := by
  have hE := S.joint_nonneg h
  obtain ⟨u,hu,he,hx⟩ := h
  refine ⟨u,hu,he,fun a t => ?_,fun a t => ?_⟩
  · exact joint_error_limit S.toOSData t (osTransfer S.toOSData t) _ (S.V a) _ he (hx a)
      (fun v => osTransfer_error _ v hE t)
  · exact joint_error_limit S.toOSData t (osUnitaryGroup S.toOSData t) _ (S.V a) _ he (hx a)
      (fun v => osUnitaryGroup_error _ v E t)

end SpatialOSData
end YangMills.OS
