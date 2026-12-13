import YangMills.OS.WilsonTimeMirror

/-!
# Cluster decomposition for continuous tests of the entire field

The exponential prefactor depends on the support. Uniform boundedness
of the correlations lets us pass to nonlocal tests without retaining
that prefactor.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

theorem local_dense : Dense {F : C(Config k,ℝ) | Local F} := by
  let s := {F : C(Config k,ℝ) | Local F}
  have d : Dense (Submodule.span ℝ s : Set C(Config k,ℝ)) := by
    apply separating_dense
    · exact ⟨∅,fun _ _ _ => rfl⟩
    · rintro f ⟨S,hS⟩ g ⟨T,hT⟩
      exact ⟨S ∪ T,fun w v he => congrArg₂ (· * ·)
        (hS w v fun x hx => he x (Finset.mem_union_left _ hx))
        (hT w v fun x hx => he x (Finset.mem_union_right _ hx))⟩
    intro w v hw
    apply read_ext
    intro x
    apply tests_ext
    intro f
    exact hw ⟨fun u => f (read u x), by fun_prop⟩
      ⟨{x},fun u t e => congrArg f (e x (Finset.mem_singleton_self _))⟩
  apply d.mono
  intro F hF
  change Local F
  induction hF using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨∅,fun _ _ _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨S,hS⟩ := hf
    obtain ⟨T,hT⟩ := hg
    exact ⟨S ∪ T,fun w v he => congrArg₂ (· + ·)
      (hS w v fun x hx => he x (Finset.mem_union_left _ hx))
      (hT w v fun x hx => he x (Finset.mem_union_right _ hx))⟩
  | smul a f _ hf =>
    obtain ⟨S,hS⟩ := hf
    exact ⟨S,fun w v he => congrArg (a • ·) (hS w v he)⟩

private theorem expect_dist (μ : ProbabilityMeasure (Config k)) (F G : C(Config k,ℝ)) :
    ‖expect μ F - expect μ G‖ ≤ ‖F-G‖ := by
  unfold expect
  rw [← integral_sub (Slice.test_integrable F.continuous) (Slice.test_integrable G.continuous)]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure (Config k))) (f := fun w => F w - G w)
    (Eventually.of_forall fun w => (F-G).norm_coe_le_norm w)

theorem continuous_expect (μ : ProbabilityMeasure (Config k)) :
    Continuous (fun F : C(Config k,ℝ) => expect μ F) :=
  (show LipschitzWith 1 (fun F : C(Config k,ℝ) => expect μ F) from
    lipschitzWith_iff_norm_sub_le.mpr fun F G => by simpa using expect_dist μ F G).continuous

variable {ι : Type} {l : Filter ι} {z : ι → Point}

theorem DLR.mixing (h : DLR β μ) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (hz : Tendsto (fun i => length₁ (z i)) l atTop) (F G : C(Config k,ℝ)) :
    Tendsto (fun i => expect μ (fun w => F w * G (spacetimeShift (z i) w))) l
      (𝓝 (expect μ F * expect μ G)) := by
  let B (i : ι) (f g : C(Config k,ℝ)) := expect μ (f * shifted (z i) g)
  have hc : Equicontinuous (fun i f => B i f G) := by
    apply (LipschitzWith.uniformEquicontinuous _ ‖G‖₊ ?_).equicontinuous
    intro i
    refine lipschitzWith_iff_norm_sub_le.mpr fun f g => (expect_dist μ (f * shifted (z i) G) (g * shifted (z i) G)).trans ?_
    rw [← sub_mul,mul_comm (‖G‖₊ : ℝ)]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (shifted_norm _ _) (norm_nonneg _))
  refine (hc.isClosed_setOf_tendsto ((continuous_expect μ).mul continuous_const)
    (l := l) (f := fun f : C(Config k,ℝ) => expect μ f * expect μ G)).closure_subset_iff.mpr ?_ (local_dense F)
  intro f hf
  have hd : Equicontinuous (fun i g => B i f g) := by
    apply (LipschitzWith.uniformEquicontinuous _ ‖f‖₊ ?_).equicontinuous
    intro i
    refine lipschitzWith_iff_norm_sub_le.mpr fun g q => (expect_dist μ (f * shifted (z i) g) (f * shifted (z i) q)).trans ?_
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (shifted_norm (z i) (g-q)) (norm_nonneg _))
  refine (hd.isClosed_setOf_tendsto (continuous_const.mul (continuous_expect μ))
    (l := l) (f := fun g : C(Config k,ℝ) => expect μ f * expect μ g)).closure_subset_iff.mpr ?_ (local_dense G)
  rintro g ⟨T,hT⟩
  obtain ⟨S,hS⟩ := hf
  have he : Tendsto (fun i => Real.exp (-(length₁ (z i) : ℝ) / lengthBound β)) l (𝓝 0) := by
    simp only [div_eq_mul_inv,mul_comm _ (lengthBound β)⁻¹,mul_neg]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hz).const_mul_atTop
        (inv_pos.mpr (lengthBound_range hb hw).1))
  change Tendsto (fun i => B i f g) l (𝓝 (expect μ f * expect μ g))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := he.const_mul
    (2 * ‖f‖ * ‖g‖ * S.card * Real.exp (decayRate β * (radius T + radius S + 1 : ℝ)))
  rw [mul_zero] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hh
  rw [Real.norm_eq_abs]
  exact h.rate_real hb hw (F := f) (G := g) hS hT (z i)

end YangMills.OS.SpatialGraph.Thermo
