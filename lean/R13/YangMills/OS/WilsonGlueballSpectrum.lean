import YangMills.OS.PositiveMoments
import YangMills.OS.CorrelationMass
import YangMills.OS.WilsonPlaquetteRate
import YangMills.OS.WilsonMassComparison
import YangMills.OS.WilsonTemporalTransfer

/-!
# The scalar glueball channel at fixed lattice spacing

The mass of this channel is defined on the law alone. It is the bottom
of the energy support seen by the centered spatial plaquette. No
isolated eigenvalue or completeness of a list of particles is required.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Filter Topology
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)} {ν : Measure ℝ}

def glueballMass (μ : ProbabilityMeasure (Config k)) := correlationMass (plaquetteCov μ)

def glueballEdge (μ : ProbabilityMeasure (Config k)) := Real.exp (-glueballMass μ)

/-- A finite scalar measure of total mass equal to the plaquette variance.
Zero may be a limit point of the transfer spectrum. -/
structure GlueballSpectrum (β : ℝ) (μ : ProbabilityMeasure (Config k)) (ν : Measure ℝ) : Prop where
  covariance : ∀ n : ℕ, plaquetteCov μ n =
    TwoSided.expect μ (fun w => spatialPlaquette 0 w * spatialPlaquette n w) -
      TwoSided.expect μ (spatialPlaquette 0) * TwoSided.expect μ (spatialPlaquette n)
  moments : PositiveMoments (plaquetteCov μ) ν
  zero_atom : ν {0} = 0
  decay : ReflectedDecay (plaquetteCov μ) (clusterRate 49 β)
  gap : Real.log 2 ≤ glueballMassBound β
  edge : IsGreatest ν.support (glueballEdge μ)

namespace GlueballSpectrum
variable (h : GlueballSpectrum β μ ν)
include h

theorem positive (n : ℕ) : 0 < plaquetteCov μ n := h.decay.pos n

theorem mass_bounds (n : ℕ) :
    Real.log 2 ≤ glueballMass μ ∧ glueballMassBound β ≤ glueballMass μ ∧
    glueballMass μ ≤ effectiveMass (plaquetteCov μ) n ∧
    effectiveMass (plaquetteCov μ) n ≤ -Real.log (plaquetteCov μ 1 / plaquetteCov μ 0) :=
  ⟨h.gap.trans (h.decay.bounds n).1,h.decay.bounds n⟩

theorem edge_bounds : 0 < glueballEdge μ ∧ glueballEdge μ ≤ 1/2 := by
  refine ⟨Real.exp_pos _,(Real.exp_le_exp.mpr (neg_le_neg (h.mass_bounds 0).1)).trans_eq ?_⟩
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2),one_div]

theorem support : ν.support ⊆ Set.Icc 0 (glueballEdge μ) :=
  fun _ hx => ⟨(h.moments.supported hx).1,h.edge.2 hx⟩

theorem exponential (n : ℕ) :
    plaquetteCov μ 0 * (plaquetteCov μ 1 / plaquetteCov μ 0) ^ n ≤ plaquetteCov μ n ∧
    plaquetteCov μ n ≤ plaquetteCov μ 0 * Real.exp (-glueballMass μ * n) ∧
    plaquetteCov μ 0 * Real.exp (-glueballMass μ * n) ≤ plaquetteCov μ 0 * (1/2)^n := by
  obtain ⟨hl,hu⟩ := h.decay.envelope n
  rw [effectiveMass,neg_neg,Real.exp_log (div_pos (h.positive _) (h.positive _))] at hl
  rw [mul_comm (-glueballMass μ),Real.exp_nat_mul]
  exact ⟨hl,hu,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.edge_bounds.1.le h.edge_bounds.2 n) (h.positive _).le⟩

theorem energy :
    let ρ := ν.map (fun x => -Real.log x)
    IsFiniteMeasure ρ ∧ IsLeast ρ.support (glueballMass μ) ∧
      ∀ n : ℕ, ∫ E, Real.exp (-E * n) ∂ρ = plaquetteCov μ n := by
  simpa only [glueballEdge,Real.log_exp,neg_neg] using
    h.moments.energy h.edge_bounds.1 h.edge h.zero_atom

theorem limits :
    Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (plaquetteCov μ n))
      atTop (𝓝 (glueballMass μ)) ∧
    Tendsto (fun n => plaquetteCov μ (n+1) / plaquetteCov μ n) atTop (𝓝 (glueballEdge μ)) ∧
    Antitone (effectiveMass (plaquetteCov μ)) ∧
    Tendsto (effectiveMass (plaquetteCov μ)) atTop (𝓝 (glueballMass μ)) ∧
    IsGLB (Set.range (effectiveMass (plaquetteCov μ))) (glueballMass μ) :=
  ⟨h.decay.log_limit,h.decay.ratio_limit,h.decay.antitone,h.decay.effective_limit,h.decay.isGLB⟩

/-- An arbitrary prefactor is allowed in both tests. At the critical
upper decay rate the variance itself suffices. -/
theorem mass_iff (a : ℝ) :
    (a ≤ glueballMass μ ↔ ∃ C : ℝ, ∀ n : ℕ, plaquetteCov μ n ≤ C * Real.exp (-a * n)) ∧
    (glueballMass μ ≤ a ↔ ∀ b > a, ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, c * Real.exp (-b * n) ≤ plaquetteCov μ n) := by
  have he (b : ℝ) (n : ℕ) : Real.exp (-b * n) = Real.exp (-b)^n := by
    rw [mul_comm,Real.exp_nat_mul]
  simp only [he]
  refine ⟨?_,h.decay.lower_iff a⟩
  rw [← h.moments.support_iff (Real.exp_pos _).le]
  have ha : a ≤ glueballMass μ ↔ glueballEdge μ ≤ Real.exp (-a) := by
    rw [glueballEdge,Real.exp_le_exp,neg_le_neg_iff]
  exact ha.trans ⟨fun hl _ hx => (h.edge.2 hx).trans hl,fun hs => hs h.edge.1⟩

theorem absolute_bound (n : ℕ) : |plaquetteCov μ n| ≤ glueballEdge μ ^ n := by
  rw [abs_of_pos (h.positive n)]
  exact (h.decay.envelope n).2.trans
    (mul_le_of_le_one_left (pow_pos h.edge_bounds.1 n).le (plaquetteCov_zero_le μ))

theorem differences (m n : ℕ) :
    HankelPositive (fun t => timeDifference 1 (plaquetteCov μ) m (t+n)) ∧
    0 < timeDifference 1 (plaquetteCov μ) m n := by
  have he := h.edge_bounds.2.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hd := Hankel.difference_bounds h.edge_bounds.1 he.le le_rfl h.absolute_bound
    h.decay.reflected m n
  exact ⟨hd.1,(mul_pos (pow_pos (sub_pos.mpr he) _) (h.positive n)).trans_le hd.2.1⟩

/-- R12's completed shift now represents the *connected* covariance,
with the actual variance in place of a unit source normalization. -/
theorem transfer :
    ∃ (D : Hankel.Data) (S : Hankel.Sector D →L[ℝ] Hankel.Sector D),
      D.cov = plaquetteCov μ ∧ ‖Hankel.source D‖^2 = plaquetteCov μ 0 ∧
      S.IsPositive ∧ ‖S‖ = glueballEdge μ ∧
      IsGreatest (spectrum ℝ S) (glueballEdge μ) ∧
      spectrum ℝ S ⊆ Set.Icc 0 (glueballEdge μ) ∧
      (∀ x : Hankel.Test D, S x = (Hankel.advance D 1 x : Hankel.Sector D)) ∧
      ∀ n : ℕ, ⟪Hankel.source D,(S ^ n) (Hankel.source D)⟫ = plaquetteCov μ n := by
  let D : Hankel.Data := ⟨plaquetteCov μ,h.decay.reflected 0⟩
  obtain ⟨S,hs,hn,he,hb,ht,hm⟩ := Hankel.spectral_edge D h.positive h.edge_bounds.1
    h.absolute_bound (h.decay.reflected 1) h.decay.ratio_limit
  refine ⟨D,S,rfl,?_,hs,hn,he,hb,ht,hm⟩
  simpa only [pow_zero,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq] using hm 0

theorem tension (hd : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ areaEndpoint) :
    5 ≤ stringTensionBound β ∧ stringTensionBound β ≤ stringTension μ ∧
    stringTensionBound β - (stringTensionBound areaEndpoint - Real.log 2) ≤ glueballMass μ ∧
    stringTension μ - tensionLoss k ≤ glueballMass μ := by
  refine ⟨stringTension_lower hb hw,(hd.stringTension_bounds hk hb hw).1,?_,?_⟩
  · linarith only [massBound_comparison hb hw,(h.mass_bounds 0).2.1]
  · linarith only [hd.tension_sub_massBound hk hb hw,(h.mass_bounds 0).2.1]

/-- Independently growing rectangles can be compared to any sequence
of times tending to infinity. Both estimators have ordinary limits. -/
theorem relative_limit (hd : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ areaEndpoint) :
    Tendsto (fun p : ℕ × ℕ × ℕ =>
      effectiveMass (plaquetteCov μ) p.1 / areaRate μ p.2.1 p.2.2)
      atTop (𝓝 (glueballMass μ / stringTension μ)) := by
  have ht : Tendsto (fun p : ℕ × ℕ × ℕ => p.1) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,0,0)).mono fun _ hp => hp.1
  have hr : Tendsto (fun p : ℕ × ℕ × ℕ => p.2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (0,n)).mono fun _ hp => hp.2
  exact (h.decay.effective_limit.comp ht).div ((hd.areaRate_limit hk hb hw).comp hr)
    (hd.stringTension_positive hk hb hw).ne'

/-- A sharp comparison using only finite plaquette covariances and square
Wilson loops. The two sides of the threshold have opposite eventual
order. No ordering is asserted at equality. -/
theorem square_threshold (hd : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ areaEndpoint)
    (a : ℝ) :
    (a * stringTension μ < glueballMass μ →
      ∀ᶠ n : ℕ in atTop, plaquetteCov μ n ^ n < ‖staticLoop μ n n‖ ^ a) ∧
    (glueballMass μ < a * stringTension μ →
      ∀ᶠ n : ℕ in atTop, ‖staticLoop μ n n‖ ^ a < plaquetteCov μ n ^ n) := by
  have ht : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    refine tendsto_atTop.2 fun p => ?_
    filter_upwards [eventually_ge_atTop (max p.1 p.2)] with n hn
    exact ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hn⟩
  have hl : Tendsto (fun n : ℕ =>
      (Real.log (plaquetteCov μ n ^ n) - Real.log (‖staticLoop μ n n‖ ^ a)) /
        ((n : ℝ) * n)) atTop (𝓝 (a * stringTension μ - glueballMass μ)) := by
    refine ((((hd.areaRate_limit hk hb hw).comp ht).const_mul a).sub h.limits.1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,areaRate_eq,Nat.cast_mul,Real.log_pow,
      Real.log_rpow (hd.norm_staticLoop_pos hk hb hw n n)]
    field_simp
    ring
  constructor
  · intro ha
    filter_upwards [hl.eventually (gt_mem_nhds (sub_neg.mpr ha)),eventually_gt_atTop 0] with n hh hn
    rw [div_lt_iff₀ (by positivity),zero_mul,sub_neg] at hh
    exact (Real.log_lt_log_iff (pow_pos (h.positive n) n)
      (Real.rpow_pos_of_pos (hd.norm_staticLoop_pos hk hb hw _ _) a)).mp hh
  · intro ha
    filter_upwards [hl.eventually (lt_mem_nhds (sub_pos.mpr ha)),eventually_gt_atTop 0] with n hh hn
    rw [lt_div_iff₀ (by positivity),zero_mul,sub_pos] at hh
    exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos (hd.norm_staticLoop_pos hk hb hw _ _) a)
      (pow_pos (h.positive n) n)).mp hh

end GlueballSpectrum
end YangMills.OS.SpatialGraph.Thermo
