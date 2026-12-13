import YangMills.OS.OSStone

/-!
# From a discrete transfer to continuous OS time

Split off the vacuum. On its complement use the continuous functional calculus
of a positive injective contraction Q. The unital power at zero is the identity.
Norm continuity of Q^(1+t) and density of the range give strong continuity at
zero even if zero belongs to the spectrum. No bounded inverse is required.
-/

noncomputable section
namespace YangMills.OS
open scoped InnerProductSpace ComplexConjugate NNReal
open Filter Topology

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

/-- Data on the fluctuation space alone. The bound q need not be optimal. -/
structure GappedStep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : ℝ) where
  Q : H →L[ℂ] H
  pos : 0 ≤ Q
  inj : Function.Injective Q
  bound : ‖Q‖ ≤ q
  rate_pos : 0 < q
  rate_lt : q < 1

namespace GappedStep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {q : ℝ} (G : GappedStep H q)

def power (t : ℝ≥0) : H →L[ℂ] H := G.Q ^ (t : ℝ)

theorem power_zero : G.power 0 = 1 := CFC.rpow_zero _ G.pos

theorem power_nat (n : ℕ) : G.power n = G.Q ^ n := by
  rw [power, NNReal.coe_natCast, CFC.rpow_natCast _ _ G.pos]

theorem power_add (s t : ℝ≥0) : G.power (s+t) = G.power s * G.power t := by
  rcases eq_or_lt_of_le s.2 with hs | hs
  · have h : s = 0 := NNReal.eq hs.symm
    rw [h, G.power_zero, zero_add, one_mul]
  simp only [power, NNReal.coe_add, CFC.rpow_def]
  erw [← cfc_mul _ _ G.Q (NNReal.continuous_rpow_const s.2).continuousOn
    (NNReal.continuous_rpow_const t.2).continuousOn]
  exact cfc_congr fun x _ => NNReal.rpow_add' (add_pos_of_pos_of_nonneg hs t.2).ne' x

theorem power_symm (t : ℝ≥0) (v w : H) :
    ⟪G.power t v, w⟫_ℂ = ⟪v, G.power t w⟫_ℂ :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
    (show 0 ≤ G.power t from CFC.rpow_nonneg)).isSymmetric v w

theorem power_bound (t : ℝ≥0) : ‖G.power t‖ ≤ q ^ (t : ℝ) := by
  rcases eq_or_lt_of_le t.2 with ht | ht
  · have h : t = 0 := NNReal.eq ht.symm
    rw [h, G.power_zero, NNReal.coe_zero, Real.rpow_zero]
    exact ContinuousLinearMap.norm_id_le
  exact (CFC.norm_rpow G.Q ht G.pos).trans_le (Real.rpow_le_rpow (norm_nonneg _) G.bound t.2)

theorem contraction (t : ℝ≥0) : ‖G.power t‖ ≤ 1 :=
  (G.power_bound t).trans (Real.rpow_le_one G.rate_pos.le G.rate_lt.le t.2)

theorem dense : DenseRange G.Q := by
  have hp := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp G.pos).isSymmetric
  have h : (LinearMap.range G.Q.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have e := hx (G.Q (G.Q x)) ⟨G.Q x,rfl⟩
    change ⟪G.Q.toLinearMap (G.Q x), x⟫_ℂ = 0 at e
    rw [hp] at e
    exact G.inj ((inner_self_eq_zero.mp e).trans (map_zero G.Q).symm)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr h)

theorem continuous_smoothed : Continuous (fun t : ℝ≥0 => G.power (t+1)) := by
  let f (t : ℝ≥0) : C(spectrum ℝ≥0 G.Q, ℝ≥0) :=
    ⟨fun x => x.val ^ ((t : ℝ) + 1),
      (NNReal.continuous_rpow_const (by positivity)).comp continuous_subtype_val⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := NNReal.continuousAt_rpow (x := p.2.val) (y := (p.1 : ℝ) + 1)
      (Or.inr (by positivity))
    exact h.comp (f := fun p : ℝ≥0 × spectrum ℝ≥0 G.Q => (p.2.val, (p.1 : ℝ) + 1))
      (by fun_prop)
  have he (t : ℝ≥0) : G.power (t+1) = cfcHom (R := ℝ≥0) G.pos (f t) := by
    rw [power, NNReal.coe_add, NNReal.coe_one, CFC.rpow_def,
      cfc_apply _ _ G.pos (NNReal.continuous_rpow_const (by positivity)).continuousOn]
    rfl
  simp_rw [he]
  exact (cfcHom_continuous (R := ℝ≥0) G.pos).comp hf

theorem continuous_power (v : H) : Continuous (fun t : ℝ≥0 => G.power t v) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    tendsto_of_dense_of_contraction (F := G.power) (G := G.power t)
      (Eventually.of_forall G.contraction) (G.contraction t) G.dense (fun w => ?_) v
  have h1 : G.power 1 = G.Q := by rw [power, NNReal.coe_one, CFC.rpow_one _ G.pos]
  have h := (G.continuous_smoothed.clm_apply (continuous_const (y := w))).tendsto t
  simpa only [G.power_add, h1, ContinuousLinearMap.mul_apply] using h

/-- Orthogonal sum of a vacuum line and the entire fluctuation Hilbert space. -/
def form (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    OSSesquilinearForm (ℂ × H) where
  form f g := conj f.1 * g.1 + ⟪f.2, g.2⟫_ℂ
  map_add_left f g h := by simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_left]; ring
  map_add_right f g h := by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring
  map_smul_left c f g := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul,
      inner_smul_left]; ring
  map_smul_right c f g := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      inner_smul_right]; ring
  conj_symm f g := by simp only [map_add, map_mul, Complex.conj_conj, inner_conj_symm]; ring
  pos_re f := by
    rw [Complex.add_re, re_inner_self_C, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg f.1.re, sq_nonneg f.1.im, sq_nonneg ‖f.2‖]

def shift (t : ℝ≥0) : ℂ × H →ₗ[ℂ] ℂ × H :=
  LinearMap.prodMap LinearMap.id (G.power t).toLinearMap

theorem shift_apply (t : ℝ≥0) (f : ℂ × H) : G.shift t f = (f.1, G.power t f.2) := rfl

def data : OSData (ℂ × H) where
  B := form H
  vac := (1,0)
  vac_norm := by simp [form]
  shift := G.shift
  shift_zero := by ext f <;> simp [shift_apply, power_zero]
  shift_add s t := by
    ext f <;> simp [shift_apply, power_add]
  shift_vac t := by simp [shift_apply]
  shift_symm t f g := by simp only [form, shift_apply, power_symm]
  os0_growth t f := by
    refine os0_growth_of_bounded _ _ _ _ ⟨((form H).form f f).re, fun n => ?_⟩
    simp only [form, shift_apply, Complex.add_re, re_inner_self_C, add_le_add_iff_left]
    exact pow_le_pow_left₀ (norm_nonneg _) (((G.power _).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (G.contraction _) (norm_nonneg _)).trans_eq (one_mul _))) _
  time_cont f g := by
    simp only [form, shift_apply]
    exact continuous_const.add (continuous_const.inner (𝕜 := ℂ) (G.continuous_power g.2))

theorem clustering : OSExpClustering G.data (-Real.log q) := by
  refine ⟨neg_pos.mpr (Real.log_neg G.rate_pos G.rate_lt), fun f => ⟨‖f.2‖^2, fun t => ?_⟩⟩
  simp only [data, form, shift_apply, inner_zero_right, inner_zero_left, add_zero, one_mul,
    mul_one, map_one, add_sub_cancel_left, neg_neg, ← Real.rpow_def_of_pos G.rate_pos]
  calc
    _ ≤ ‖f.2‖ * ‖G.power t f.2‖ := norm_inner_le_norm _ _
    _ ≤ ‖f.2‖ * (q ^ (t : ℝ) * ‖f.2‖) := mul_le_mul_of_nonneg_left
      (((G.power t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (G.power_bound t) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end GappedStep
end YangMills.OS
