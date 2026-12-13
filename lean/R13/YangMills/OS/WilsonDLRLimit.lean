import YangMills.OS.WilsonDLR
import YangMills.OS.WilsonLocalUniqueness

/-!
# Prescribed-boundary thermodynamic limits

The regions need only eventually contain each site. Exterior configurations
may change with the volume. Compactness gives existence, and the two-copy
estimate gives uniqueness and uniform control at finite depth.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ ν : ProbabilityMeasure (Config k)}
  {R : ℕ → Finset Point} {w : ℕ → Config k}

def Exhausts (R : ℕ → Finset Point) : Prop := ∀ z, ∀ᶠ i in atTop, z ∈ R i

theorem boxes_exhaust : Exhausts box :=
  fun z => (eventually_ge_atTop (length₁ z)).mono fun _ hz => mem_box hz

theorem dlr_of_tendsto (hr : Exhausts R)
    (ht : Tendsto (fun i => gibbs (R i) β (w i)) atTop (𝓝 μ)) : DLR β μ := by
  apply LocalLaw.dlr
  intro z b F hf
  apply tendsto_nhds_unique (weak_expect ht
    (F := fun x => Real.exp (-(β * energy (roots z) x)) * F (pin z b * x)) (by fun_prop))
  exact (weak_expect ht (F := fun x => Real.exp (-(β * energy (roots z) x)) * F x)
    (by fun_prop)).congr' ((hr z).mono fun i hi => (gibbs_lawOn _ _ (w i) z hi b F hf).symm)

theorem dlr_exists (k : ℕ) [NeZero k] (β : ℝ) :
    ∃ μ : ProbabilityMeasure (Config k), DLR β μ := by
  obtain ⟨μ,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun i => gibbs (box i) β (1 : Config k))
  exact ⟨μ,dlr_of_tendsto (R := box ∘ φ) (w := fun _ => 1)
    (fun z => hφ.tendsto_atTop.eventually (boxes_exhaust z)) ht⟩

theorem DLR.unique (h : DLR β μ) (g : DLR β ν)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) : μ = ν :=
  h.localLaw.unique g.localLaw hb hw

theorem DLR.exhaustion (h : DLR β μ) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (hr : Exhausts R) (w : ℕ → Config k) :
    Tendsto (fun i => gibbs (R i) β (w i)) atTop (𝓝 μ) := by
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨ν,l,hl,ht⟩ := CompactSpace.tendsto_subseq (fun i => gibbs (R (ns i)) β (w (ns i)))
  have g : DLR β ν := dlr_of_tendsto (R := R ∘ ns ∘ l) (w := w ∘ ns ∘ l)
    (fun z => (hn.comp hl.tendsto_atTop).eventually (hr z)) ht
  exact ⟨l, (g.unique h hb hw) ▸ ht⟩

/-- Uniform in every exterior configuration, without an exceptional set. -/
theorem DLR.boundary_rate (h : DLR β μ) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    {A S : Finset Point} {F : C(Config k,ℝ)} (hs : OnSites S F) {n : ℕ}
    (ha : ∀ z, length₁ z ≤ radius S + 2*n → z ∈ A) (v : Config k) :
    |resample A β F v - expect μ F| ≤ 2 * ‖F‖ * S.card * (1/2 : ℝ)^n :=
  BallLaw.compare (μ := gibbs A β v) (fun z hz => gibbs_lawOn A β v z (ha z hz))
    (h.localLaw.ball _) hb hw hs

/-- Every nonzero nonnegative continuous local test has positive mean.
In particular a nonconstant local observable cannot be almost surely constant. -/
theorem DLR.positive_local (h : DLR β μ) {F : Config k → ℝ} (hf : Continuous F)
    {S : Finset Point} (hs : OnSites S F) (hn : 0 ≤ F) {x : Config k} (hx : F x ≠ 0) :
    0 < expect μ F := by
  letI : Measure.IsHaarMeasure (sunHaarProb k) := by unfold sunHaarProb; infer_instance
  have hp (v : Config k) : 0 < resample S β F v := by
    rw [resample_eq S β v hf]
    apply div_pos _ (partition_pos S β v)
    let u : Interior S k := fun z => read x z
    have he : F (fill S v u) = F x := hs _ _ fun z hz => by simp [read_fill,hz,u]
    refine integral_pos_of_integrable_nonneg_nonzero (x := u) (by fun_prop)
      (test_integrable (by fun_prop)) (fun a => mul_nonneg (Real.exp_pos _).le (hn _)) ?_
    exact mul_ne_zero (Real.exp_pos _).ne' (he.symm ▸ hx)
  rw [← h.invariant S hf,expect,integral_pos_iff_support_of_nonneg
    (fun v => (hp v).le) (test_integrable (continuous_resample S β hf))]
  have he : Function.support (resample S β F) = Set.univ :=
    Set.eq_univ_of_forall (fun v => (hp v).ne')
  rw [he,measure_univ]
  exact zero_lt_one

theorem unique_dlr (k : ℕ) [NeZero k] (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    ∃! μ : ProbabilityMeasure (Config k), DLR β μ := by
  obtain ⟨μ,h⟩ := dlr_exists k β
  exact ⟨μ,h,fun _ g => g.unique h hb hw⟩

end YangMills.OS.SpatialGraph.Thermo
