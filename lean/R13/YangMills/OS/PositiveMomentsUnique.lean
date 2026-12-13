import YangMills.OS.PositiveMoments
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Determinacy of the transfer measure from integer moments -/

noncomputable section
namespace YangMills.OS.PositiveMoments
open MeasureTheory Filter Topology Polynomial

variable {u : ℕ → ℝ} {ν ρ : Measure ℝ} (h : PositiveMoments u ν) (g : PositiveMoments u ρ)

include h g in
theorem polynomial (p : ℝ[X]) : ∫ x, p.eval x ∂ν = ∫ x, p.eval x ∂ρ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (h.integrable p.continuous) (h.integrable q.continuous),
      integral_add (g.integrable p.continuous) (g.integrable q.continuous),hp,hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,integral_const_mul,h.moment,g.moment]

include h in
private theorem approximation {f : ℝ → ℝ} (hf : Continuous f) (p : ℝ[X]) {ε : ℝ}
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - f x| < ε) :
    |(∫ x, p.eval x ∂ν) - ∫ x, f x ∂ν| ≤ ε * u 0 := by
  letI := h.finite
  rw [← integral_sub (h.integrable p.continuous) (h.integrable hf),← h.mass,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
  rw [Real.norm_eq_abs]
  exact (hp x (h.supported hx)).le

include h g in
theorem unique : ν = ρ := by
  letI := h.finite
  letI := g.finite
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  have ht : Tendsto (fun ε : ℝ => ε * (u 0 + u 0)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul_const (u 0 + u 0)
  refine le_antisymm (ge_of_tendsto ht ?_) (abs_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn ε hε
  have h₁ := h.approximation f.continuous p hp
  have h₂ := g.approximation f.continuous p hp
  rw [h.polynomial g p,abs_sub_comm] at h₁
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end YangMills.OS.PositiveMoments
