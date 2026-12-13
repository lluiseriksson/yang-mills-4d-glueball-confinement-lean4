import YangMills.OS.WilsonExterior

/-! # Boundary insensitivity by a positive two-copy expansion -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Finset TemporalClusters
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k r n : ℕ} [NeZero k] {β : ℝ} {μ ν : ProbabilityMeasure (Config k)}
  {S T : Finset Point} {F G : C(Config k,ℝ)}

theorem contrast_bound (F G : C(Config k,ℝ)) (p : Pair k) :
    |contrast F G p| ≤ 2 * ‖F‖ * ‖G‖ := by
  rw [contrast,abs_mul]
  refine mul_le_mul ?_ (by simpa using G.norm_coe_le_norm p.1) (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))

theorem contrast_integral (μ ν : ProbabilityMeasure (Config k)) (F G : C(Config k,ℝ)) :
    (∫ p, contrast F G p ∂replicas μ ν) =
    expect μ (fun w => F w * G w) - expect ν F * expect μ G := by
  have he (p : Pair k) : contrast F G p = F p.1 * G p.1 - G p.1 * F p.2 := by
    unfold contrast
    ring
  simp_rw [he]
  rw [integral_sub (test_integrable (by fun_prop)) (test_integrable (by fun_prop)),
    integral_prod_mul (fun w => G w) (fun w => F w),integral_prod _ (test_integrable (by fun_prop))]
  simp only [integral_const,probReal_univ,one_smul,TwoSided.expect]
  rw [mul_comm]

/-- Keep the actual upper bound on the activity in the expansion. -/
theorem BallLaw.boundary_decay_of_activity (h : BallLaw β μ r) (g : BallLaw β ν r)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hu : ∀ a (p : Pair k), 0 ≤ active β (patch r) a p ∧ active β (patch r) a p ≤ δ)
    (hs : OnSites S F) (ht : OnSites T G)
    (hin : ∀ x ∈ S, n ≤ depth r x) (hout : ∀ x ∈ T, depth r x = 0) :
    |expect μ (fun w => F w * G w) - expect ν F * expect μ G| ≤
      2 * ‖F‖ * ‖G‖ * S.card * (25 * δ)^n := by
  have H := integral_bound (sites (patch r)) (depth r) (replicas μ ν)
    (depth_step r) (sites_degree _) (by norm_num) (n := n) (fun x : S => x.val)
    (fun x => hin x x.property) (weight₂ β (patch r)) (contrast F G) (active β (patch r))
    (continuous_weight₂ _ _) (by unfold contrast; fun_prop) (continuous_active _ _)
    (fun p => by unfold weight₂ bare; positivity)
    (by positivity : 0 ≤ 2 * ‖F‖ * ‖G‖) (contrast_bound F G) hd hu (h.cancel g hs ht hout)
  simp_rw [restore] at H
  rw [integral_const_mul,contrast_integral,abs_mul,abs_of_pos (Real.exp_pos _),
    integral_const,probReal_univ,one_smul,Fintype.card_coe,
    mul_comm (Real.exp _)] at H
  exact le_of_mul_le_mul_right H (Real.exp_pos _)

/-- Each two units of ℓ¹ separation yield a factor of at most 1/2.
The laws may differ. No condition on the exterior observable's support
size enters the bound. -/
theorem BallLaw.boundary_decay (h : BallLaw β μ r) (g : BallLaw β ν r)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) (hs : OnSites S F) (ht : OnSites T G)
    (hin : ∀ x ∈ S, n ≤ depth r x) (hout : ∀ x ∈ T, depth r x = 0) :
    |expect μ (fun w => F w * G w) - expect ν F * expect μ G| ≤
      2 * ‖F‖ * ‖G‖ * S.card * (1/2 : ℝ)^n := by
  have H := h.boundary_decay_of_activity g (by norm_num : (0 : ℝ) ≤ 1/50)
    (active_bound hb.le hw _) hs ht hin hout
  rwa [show (25 : ℝ) * (1/50) = 1/2 by norm_num] at H

def radius (S : Finset Point) := S.sup length₁

theorem le_radius {x : Point} (hx : x ∈ S) : length₁ x ≤ radius S := le_sup hx

theorem BallLaw.compare (h : BallLaw β μ (radius S + 2*n)) (g : BallLaw β ν (radius S + 2*n))
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) (hs : OnSites S F) :
    |expect μ F - expect ν F| ≤ 2 * ‖F‖ * S.card * (1/2 : ℝ)^n := by
  have H := h.boundary_decay g hb hw hs (G := 1) (T := ∅) (fun _ _ _ => rfl)
    (n := n) (fun x hx => by have := le_radius hx; unfold depth; omega) (by simp)
  simpa only [ContinuousMap.one_apply,norm_one,mul_one,TwoSided.expect,
    integral_const,probReal_univ,one_smul] using H

theorem LocalLaw.same_local (h : LocalLaw β μ) (g : LocalLaw β ν)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) (hs : OnSites S F) :
    expect μ F = expect ν F := by
  have he (n : ℕ) : |expect μ F - expect ν F| ≤ 2 * ‖F‖ * S.card * (1/2 : ℝ)^n :=
    (h.ball _).compare (g.ball _) hb hw hs
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).const_mul (2 * ‖F‖ * S.card)
  rw [mul_zero] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto ht (Filter.Eventually.of_forall he)))

end YangMills.OS.SpatialGraph.Thermo
