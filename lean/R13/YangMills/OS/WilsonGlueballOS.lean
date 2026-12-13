import YangMills.OS.OSVectorMeasure
import YangMills.OS.PositiveMomentsUnique
import YangMills.OS.WilsonGlueballSpectrum

/-!
# The plaquette spectral measure on the physical Wilson reconstruction

One DLR probability gives the plaquette measure, rectangular confinement
and the joint space-time OS system. The plaquette edge belongs to the
physical transfer spectrum. It only describes the part seen by this test.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Thermo TwoSided Filter Topology
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

namespace Thermo
variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (A : Reconstruction μ H) (L : Limit hb φ μ)

local notation "D" => SpatialOSData.toOSData (A.system L)
local notation "T" => osTransfer D 1
local notation "v" => A.excitation L

theorem Reconstruction.glueball_spectrum (hw : β ≤ areaEndpoint) :
    ∃ ν : Measure ℝ, VectorMeasure T v ν ∧ GlueballSpectrum β μ ν ∧
      glueballEdge μ ∈ spectrum ℝ T := by
  obtain ⟨ν,hν⟩ := vectorMeasure_exists (osTransfer_isSelfAdjoint D 1) v
  have hm : PositiveMoments (plaquetteCov μ) ν := by
    refine ⟨hν.finite,fun x hx => ?_,fun n => ?_⟩
    · letI := osHilbert_nontrivial D
      have hs := hν.supported hx
      exact ⟨osTransfer_spectrum_nonneg D 1 x hs,(le_abs_self x).trans
        ((abs_le_norm_of_mem_spectrum_real (osTransfer_isSelfAdjoint D 1) hs).trans
          (osTransfer_norm_le_one D 1))⟩
    · rw [hν.moment (osTransfer_isSelfAdjoint D 1),osTransfer_pow,nsmul_eq_mul,mul_one,
        A.excitation_time,Complex.ofReal_re]
      rfl
  have hd : ReflectedDecay (plaquetteCov μ) (clusterRate 49 β) :=
    ⟨A.plaquette_pos L,hm.reflection,clusterRate_pos (by decide) hb,L.plaquette_decay hw⟩
  have he : IsGreatest ν.support (glueballEdge μ) := hm.edge (Real.exp_pos _) hd.pos
    hd.ratio_limit (fun n => (hd.envelope n).2)
  exact ⟨ν,hν,⟨L.plaquette_covariance,hm,hν.zero_atom (osTransfer_nonneg D 1)
    (osTransfer_denseRange D 1),hd,glueballMassBound_lower hb hw,he⟩,hν.supported he.1⟩

theorem DLR.glueball_spectrum (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ areaEndpoint) : ∃! ν : Measure ℝ, GlueballSpectrum β μ ν := by
  obtain ⟨_,η,L',_,hu,_,_,E,ng,ip,cs,B,_⟩ := sun_3d_temporal_transfer (k := k) hk hb hw
  rw [(hu μ).mp h]
  obtain ⟨ν,_,hg,_⟩ := B.glueball_spectrum L' hw
  exact ⟨ν,hg,fun _ hf => hf.moments.unique hg.moments⟩

theorem DLR.plaquette_mass_gap (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ areaEndpoint) :
    Real.log 2 ≤ glueballMass μ ∧ 5 ≤ stringTension μ ∧
    (∀ n, 0 < plaquetteCov μ n ∧ plaquetteCov μ n ≤
      plaquetteCov μ 0 * Real.exp (-glueballMass μ * n)) ∧
    Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (plaquetteCov μ n))
      atTop (𝓝 (glueballMass μ)) ∧
    Tendsto (effectiveMass (plaquetteCov μ)) atTop (𝓝 (glueballMass μ)) := by
  obtain ⟨ν,hg,_⟩ := h.glueball_spectrum hk hb hw
  exact ⟨(hg.mass_bounds 0).1,(stringTension_lower hb hw).trans (h.stringTension_bounds hk hb hw).1,
    fun n => ⟨hg.positive n,(hg.exponential n).2.1⟩,hg.limits.1,hg.decay.effective_limit⟩

theorem Limit.su3_plaquette_variance {η : ProbabilityMeasure (Config 3)}
    (L : Limit hb φ η) (hw : β ≤ areaEndpoint) : 1/21 ≤ plaquetteCov η 0 := by
  have hu : β ≤ 1/1568 := by
    unfold areaEndpoint at hw
    linarith only [hw,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 393/392)]
  have he : 15/16 ≤ Real.exp (-(98*β)) :=
    le_trans (by linarith only [hu]) (Real.add_one_le_exp _)
  have he' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15/16) he 2
  have hv := mul_le_mul_of_nonneg_left L.variance (sq_nonneg (Real.exp (-(98*β))))
  rw [← mul_assoc,← mul_pow,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_pow,one_mul,
    traceVariance_three] at hv
  unfold plaquetteCov
  linarith only [he',hv]

end Thermo

/-- Fixed lattice spacing. All spectral objects below are built from
the same full periodic limit and its centered plaquette vector. -/
theorem sun_3d_glueball_spectrum {k : ℕ} [NeZero k] {β : ℝ} (hk : 2 ≤ k)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < Real.log 2 ∧ 5 ≤ stringTensionBound β ∧
    ∃ (μ : ProbabilityMeasure (Config k)) (L : Limit hb id μ) (ν : Measure ℝ),
      DLR β μ ∧ (∀ η, DLR β η ↔ η = μ) ∧ Hypercubic μ ∧
      TemporalConfinement β μ ∧ GlueballSpectrum β μ ν ∧
      Real.log 2 ≤ glueballMass μ ∧ 5 ≤ stringTension μ ∧
      stringTension μ - tensionLoss k ≤ glueballMass μ ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), EuclideanOS A L ∧
        VectorMeasure (osTransfer (A.system L).toOSData 1) (A.excitation L) ν ∧
        glueballEdge μ ∈ spectrum ℝ (osTransfer (A.system L).toOSData 1) := by
  obtain ⟨hl,μ,L,h,hu,hs,hc,H,ng,ip,cs,A,ho⟩ := sun_3d_temporal_transfer (k := k) hk hb hw
  obtain ⟨ν,hν,hg,he⟩ := A.glueball_spectrum L hw
  exact ⟨Real.log_pos (by norm_num),hl,μ,L,ν,h,hu,hs,hc,hg,(hg.mass_bounds 0).1,
    hl.trans hc.tension.1,(hg.tension h hk hb hw).2.2.2,H,ng,ip,cs,A,ho,hν,he⟩

/-- A nonzero coupling, explicit variance floor, odd separation and
finite two-sided estimates on the actual mass and tension. -/
theorem su3_glueball_spectrum :
    0 < areaEndpoint ∧
    ∃ (μ : ProbabilityMeasure (Config 3)) (L : Limit areaEndpoint_pos id μ) (ν : Measure ℝ),
      DLR areaEndpoint μ ∧ (∀ η, DLR areaEndpoint η ↔ η = μ) ∧ Hypercubic μ ∧
      TemporalConfinement areaEndpoint μ ∧ GlueballSpectrum areaEndpoint μ ν ∧
      1/21 ≤ ν.real Set.univ ∧ 0 < plaquetteCov μ 3 ∧
      plaquetteCov μ 3 ≤ plaquetteCov μ 0 / 8 ∧
      Real.log 2 ≤ glueballMass μ ∧ glueballMass μ ≤ effectiveMass (plaquetteCov μ) 3 ∧
      5 ≤ stringTension μ ∧ stringTension μ ≤ 15 * glueballMass μ ∧
      0 < (staticLoop μ 2 3).re ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), EuclideanOS A L ∧
        VectorMeasure (osTransfer (A.system L).toOSData 1) (A.excitation L) ν := by
  obtain ⟨_,_,μ,L,ν,h,hu,hs,hc,hg,hm,ht,_,H,ng,ip,cs,A,ho,hν,_⟩ :=
    sun_3d_glueball_spectrum (k := 3) (by decide) areaEndpoint_pos le_rfl
  refine ⟨areaEndpoint_pos,μ,L,ν,h,hu,hs,hc,hg,?_,hg.positive 3,?_,hm,
    (hg.mass_bounds 3).2.2.1,ht,?_,h.staticLoop_pos (by decide) areaEndpoint_pos le_rfl 2 3,
    H,ng,ip,cs,A,ho,hν⟩
  · rw [hg.moments.mass]
    exact L.su3_plaquette_variance le_rfl
  · exact (hg.exponential 3).2.1.trans ((hg.exponential 3).2.2.trans_eq (by ring))
  · have hb := h.su3_tension_sub_massBound areaEndpoint_pos le_rfl
    rw [glueballMassBound_endpoint] at hb
    linarith only [hb,hm]

end YangMills.OS.SpatialGraph
