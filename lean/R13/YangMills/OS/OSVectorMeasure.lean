import YangMills.OS.OSTimeEvolution

/-!
# Scalar spectral measure of an OS vector

Represent the real continuous functional calculus on the one-step
spectrum by a finite positive measure. Dense range rules out an atom
at zero even when zero is a spectral value.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 600000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {v : H} {ν : Measure ℝ}

/-- The measure is unnormalized. Its mass is the squared norm of the vector. -/
structure VectorMeasure (T : H →L[ℂ] H) (v : H) (ν : Measure ℝ) : Prop where
  finite : IsFiniteMeasure ν
  supported : ν.support ⊆ spectrum ℝ T
  integral : ∀ f : ℝ → ℝ, Continuous f → ∫ x, f x ∂ν = (⟪v,cfc f T v⟫_ℂ).re

theorem vectorMeasure_exists (hT : IsSelfAdjoint T) (v : H) :
    ∃ ν : Measure ℝ, VectorMeasure T v ν := by
  let X := spectrum ℝ T
  let A := cfcHom (R := ℝ) hT
  let F : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => (⟪v,A f.toContinuousMap v⟫_ℂ).re
      map_add' := by
        intro f g
        change (⟪v,A (f.toContinuousMap + g.toContinuousMap) v⟫_ℂ).re = _
        rw [map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
      map_smul' := by
        intro c f
        change (⟪v,A (c • f.toContinuousMap) v⟫_ℂ).re = c * _
        rw [map_smul]
        change (⟪v,(c : ℂ) • (A f.toContinuousMap v)⟫_ℂ).re = _
        rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] }
  have hp (f : CompactlySupportedContinuousMap X ℝ) (hf : 0 ≤ f) : 0 ≤ F f := by
    have ha : 0 ≤ A f.toContinuousMap := by
      have hh : (0 : C(X,ℝ)) ≤ f.toContinuousMap := hf
      simpa only [map_zero] using cfcHom_mono hT hh
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp ha).re_inner_nonneg_right v
  let Λ := PositiveLinearMap.mk₀ F hp
  let ρ := RealRMK.rieszMeasure Λ
  have hm : Measurable (Subtype.val : X → ℝ) := measurable_subtype_coe
  refine ⟨ρ.map Subtype.val, inferInstance, Measure.support_subset_of_isClosed
    (spectrum.isClosed T) ?_, fun f hf => ?_⟩
  · exact (ae_map_iff hm.aemeasurable (spectrum.isClosed T).measurableSet).mpr
      (ae_of_all _ fun x => x.property)
  · rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,cfc_apply f T hT hf.continuousOn]
    exact RealRMK.integral_rieszMeasure Λ
      ⟨⟨fun x => f x.val,hf.comp continuous_subtype_val⟩,HasCompactSupport.of_compactSpace _⟩

namespace VectorMeasure

theorem moment (h : VectorMeasure T v ν) (hT : IsSelfAdjoint T) (n : ℕ) :
    ∫ x, x ^ n ∂ν = (⟪v,(T ^ n) v⟫_ℂ).re := by
  rw [h.integral _ (by fun_prop),cfc_apply _ T hT (by fun_prop)]
  change (⟪v,cfcHom hT (((ContinuousMap.id ℝ).restrict (spectrum ℝ T)) ^ n) v⟫_ℂ).re = _
  rw [map_pow,cfcHom_id]

theorem integrable (h : VectorMeasure T v ν) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f ν := by
  letI := h.finite
  have ha : ν.restrict (spectrum ℝ T) = ν :=
    Measure.restrict_eq_self_of_ae_mem (Filter.mem_of_superset Measure.support_mem_ae h.supported)
  have hi := hf.continuousOn.integrableOn_compact (μ := ν) (spectrum.isCompact T)
  rwa [IntegrableOn,ha] at hi

/-- Triangular cutoffs of width ε converge strongly to zero. On the
range of T this follows from the uniform estimate x fε(x) ≤ ε. -/
theorem zero_atom (h : VectorMeasure T v ν) (hp : 0 ≤ T) (hd : DenseRange T) :
    ν {0} = 0 := by
  letI := h.finite
  letI := clm_nonnegSpectrumClass_real H
  have hpos (x : ℝ) (hx : x ∈ spectrum ℝ T) : 0 ≤ x := spectrum_nonneg_of_nonneg hp hx
  let f (ε x : ℝ) := max (1 - x / ε) 0
  have hc (ε : ℝ) : Continuous (f ε) := by unfold f; fun_prop
  have hf (ε x : ℝ) (he : 0 < ε) (hx : 0 ≤ x) : f ε x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _,max_le (sub_le_self _ (div_nonneg hx he.le)) zero_le_one⟩
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hl : Tendsto (fun ε => cfc (f ε) T v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_dense_of_contraction (F := fun ε => cfc (f ε) T)
      (G := 0) _ (by simp) hd _ v
    · filter_upwards [hε] with ε he
      refine norm_cfc_le zero_le_one fun x hx => ?_
      obtain ⟨hl,hu⟩ := hf ε x he (hpos _ hx)
      rwa [Real.norm_of_nonneg hl]
    · intro w
      rw [ContinuousLinearMap.zero_apply,tendsto_zero_iff_norm_tendsto_zero]
      have ht : Tendsto (fun ε : ℝ => ε * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul_const ‖w‖
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
      filter_upwards [hε] with ε he
      apply (cfc (f ε) T * T).le_of_opNorm_le _ w
      conv_lhs => arg 1; rhs; rw [← cfc_id' ℝ T (IsSelfAdjoint.of_nonneg hp)]
      rw [← cfc_mul _ (fun x : ℝ => x) T (hc ε).continuousOn (by fun_prop)]
      refine norm_cfc_le he.le fun x hx => ?_
      have hx' : 0 ≤ x := hpos _ hx
      obtain ⟨hl,hu⟩ := hf ε x he hx'
      change ‖f ε x * x‖ ≤ ε
      rw [Real.norm_of_nonneg (mul_nonneg hl hx')]
      by_cases hxe : x ≤ ε
      · exact (mul_le_of_le_one_left hx' hu).trans hxe
      · rw [show f ε x = 0 from max_eq_right
          (sub_nonpos.mpr ((one_le_div he).mpr (le_of_not_ge hxe))),zero_mul]
        exact he.le
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hl)
  rw [inner_zero_right] at ht
  apply (measureReal_eq_zero_iff).mp
  refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
  filter_upwards [hε] with ε he
  rw [Function.comp_apply,← h.integral (f ε) (hc ε),
    ← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
  refine integral_mono ((integrable_const _).indicator (measurableSet_singleton _))
    (h.integrable (hc ε)) fun x => ?_
  by_cases hx : x = 0
  · simp [hx,f]
  · simp only [Set.indicator_of_notMem (show x ∉ ({0} : Set ℝ) from hx)]
    exact le_max_right _ _

end VectorMeasure
end YangMills.OS
