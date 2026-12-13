import YangMills.OS.HankelTransfer
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sharp decay and the support of a positive moment measure

The top of the support detects the optimal exponential base even if
the bound allows an arbitrary constant. A spectral value need not be
an atom. The lower bound therefore uses an open interval below it.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory Filter Topology

structure PositiveMoments (u : ℕ → ℝ) (ν : Measure ℝ) : Prop where
  finite : IsFiniteMeasure ν
  supported : ν.support ⊆ Set.Icc 0 1
  moment : ∀ n : ℕ, ∫ x, x ^ n ∂ν = u n

namespace PositiveMoments
variable {u : ℕ → ℝ} {ν : Measure ℝ} (h : PositiveMoments u ν)
include h

theorem mass : ν.real Set.univ = u 0 := by
  simpa only [pow_zero,integral_const,smul_eq_mul,mul_one] using h.moment 0

theorem integrable {f : ℝ → ℝ} (hf : Continuous f) : Integrable f ν := by
  letI := h.finite
  have he : ν.restrict (Set.Icc 0 1) = ν :=
    Measure.restrict_eq_self_of_ae_mem (Filter.mem_of_superset Measure.support_mem_ae h.supported)
  have hi := hf.continuousOn.integrableOn_compact (μ := ν) (isCompact_Icc (a := 0) (b := 1))
  rwa [IntegrableOn,he] at hi

theorem reflection (n : ℕ) : HankelPositive (fun t => u (t+n)) := by
  intro c
  let F (i j : ℕ) (x : ℝ) := c i * c j * x^(i+j+n)
  have hi (i j : ℕ) : Integrable (F i j) ν := h.integrable (by unfold F; fun_prop)
  have he (i j : ℕ) : c i * c j * u (i+j+n) = ∫ x, F i j x ∂ν := by
    rw [← h.moment,← integral_const_mul]
  simp only [Finsupp.sum,he]
  have hrow (i : ℕ) := integral_finset_sum c.support (fun j _ => hi i j)
  simp_rw [← hrow]
  rw [← integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  apply integral_nonneg_of_ae
  filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
  have he' : (∑ i ∈ c.support, ∑ j ∈ c.support, F i j x) =
      (∑ i ∈ c.support, c i * x^i)^2 * x^n := by
    rw [sq,Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold F
    rw [pow_add,pow_add]
    ring
  rw [he']
  exact mul_nonneg (sq_nonneg _) (pow_nonneg (h.supported hx).1 _)

theorem upper {r : ℝ} (hr : ν.support ⊆ Set.Iic r) (n : ℕ) : u n ≤ u 0 * r ^ n := by
  letI := h.finite
  rw [← h.moment,← h.mass,← smul_eq_mul,← integral_const]
  refine integral_mono_ae (h.integrable (by fun_prop)) (integrable_const _) ?_
  filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
  exact pow_le_pow_left₀ (h.supported hx).1 (hr hx) n

theorem lower {r a : ℝ} (hr : r ∈ ν.support) (ha : 0 ≤ a) (har : a < r) :
    0 < ν.real (Set.Ioi a) ∧ ∀ n, ν.real (Set.Ioi a) * a ^ n ≤ u n := by
  letI := h.finite
  have hm := (Measure.mem_support_iff_forall _).mp hr _ (Ioi_mem_nhds har)
  refine ⟨ENNReal.toReal_pos hm.ne' (measure_ne_top _ _),fun n => ?_⟩
  rw [← h.moment,← smul_eq_mul,← integral_indicator_const _ measurableSet_Ioi]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi)
    (h.integrable (by fun_prop)) ?_
  filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
  by_cases hx' : x ∈ Set.Ioi a
  · rw [Set.indicator_of_mem hx']
    exact pow_le_pow_left₀ ha (le_of_lt hx') n
  · rw [Set.indicator_of_notMem hx']
    exact pow_nonneg (h.supported hx).1 _

theorem support_iff {q : ℝ} (hq : 0 ≤ q) :
    ν.support ⊆ Set.Iic q ↔ ∃ C : ℝ, ∀ n, u n ≤ C * q ^ n := by
  refine ⟨fun hs => ⟨_,h.upper hs⟩,?_⟩
  rintro ⟨C,hC⟩ r hr
  change r ≤ q
  by_contra! hqr
  obtain ⟨a,hqa,har⟩ := exists_between hqr
  have ha := hq.trans_lt hqa
  obtain ⟨hp,hl⟩ := h.lower hr ha.le har
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq ha.le)
    ((div_lt_one ha).mpr hqa)).const_mul C
  have hh : ν.real (Set.Ioi a) ≤ C * 0 := by
    apply ge_of_tendsto ht
    refine Eventually.of_forall fun n => ?_
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos ha n)]
    exact (hl n).trans (hC n)
  rw [mul_zero] at hh
  exact hp.not_ge hh

theorem edge {r : ℝ} (hr : 0 < r) (hp : ∀ n, 0 < u n)
    (ht : Tendsto (fun n => u (n+1) / u n) atTop (𝓝 r))
    (hu : ∀ n, u n ≤ u 0 * r ^ n) : IsGreatest ν.support r := by
  have hs := (h.support_iff hr.le).mpr ⟨u 0,hu⟩
  have hn : ν ≠ 0 := by
    intro hz
    have hz' := h.moment 0
    rw [hz,integral_zero_measure] at hz'
    exact (hp 0).ne hz'
  have hc := isCompact_Icc.of_isClosed_subset Measure.isClosed_support h.supported
  obtain ⟨a,ha⟩ := hc.exists_isGreatest (Measure.nonempty_support hn)
  have hra : r ≤ a := by
    apply le_of_tendsto ht
    refine Eventually.of_forall fun n => (div_le_iff₀ (hp n)).mpr ?_
    rw [← h.moment,← h.moment,← integral_const_mul]
    refine integral_mono_ae (h.integrable (by fun_prop)) (h.integrable (by fun_prop)) ?_
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (ha.2 hx) (pow_nonneg (h.supported hx).1 _)
  rw [le_antisymm hra (hs ha.1)]
  exact ha

/-- Change from the transfer variable x to the energy E = -log x. -/
theorem energy {r : ℝ} (hr : 0 < r) (he : IsGreatest ν.support r) (hz : ν {0} = 0) :
    let ρ := ν.map (fun x => -Real.log x)
    IsFiniteMeasure ρ ∧ IsLeast ρ.support (-Real.log r) ∧
      ∀ n : ℕ, ∫ E, Real.exp (-E * n) ∂ρ = u n := by
  letI := h.finite
  let g (x : ℝ) := -Real.log x
  have hg : Measurable g := Real.measurable_log.neg
  have hx : ∀ᵐ x ∂ν, x ≠ 0 := by simpa [ae_iff] using hz
  have hm : g r ∈ (ν.map g).support := by
    rw [Measure.mem_support_iff_forall]
    intro s hs
    have hcont : ContinuousAt g r := (Real.continuousAt_log hr.ne').neg
    exact ((Measure.mem_support_iff_forall _).mp he.1 (g ⁻¹' s) (hcont hs)).trans_le
      (Measure.le_map_apply hg.aemeasurable s)
  refine ⟨inferInstance,⟨hm,?_⟩,fun n => ?_⟩
  · have hs : ∀ᵐ y ∂ν.map g, y ∈ Set.Ici (g r) := by
      apply (ae_map_iff hg.aemeasurable (p := fun y => y ∈ Set.Ici (g r)) measurableSet_Ici).mpr
      filter_upwards [Measure.support_mem_ae (μ := ν),hx] with x hs hn
      exact neg_le_neg (Real.log_le_log (lt_of_le_of_ne (h.supported hs).1 (Ne.symm hn))
        (he.2 hs))
    exact fun _ hy => Measure.support_subset_of_isClosed isClosed_Ici hs hy
  · rw [integral_map hg.aemeasurable (by fun_prop),← h.moment]
    refine integral_congr_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := ν),hx] with x hs hn
    dsimp [g]
    rw [neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log
      (lt_of_le_of_ne (h.supported hs).1 (Ne.symm hn))]

end PositiveMoments
end YangMills.OS
