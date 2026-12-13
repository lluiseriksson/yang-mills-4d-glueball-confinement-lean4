import YangMills.OS.OSRealStep
import YangMills.OS.OSUpperEnergy

/-!
# Real states in the OS completion

The embedded real states have dense complex span. Small one-step matrix
elements on unit vectors force an unbounded Hamiltonian form.
-/

noncomputable section
namespace YangMills.OS
open Filter Topology
open scoped InnerProductSpace

namespace RealStep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {q : ℝ} (R : RealStep H q)

theorem embed_norm (v : H) : ‖R.embed v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← re_inner_self_C, R.embed_inner, Complex.ofReal_re, real_inner_self_eq_norm_sq]

theorem embed_injective : Function.Injective R.embed := by
  intro x y he
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have h (z : H) : ⟪x,z⟫_ℝ = ⟪y,z⟫_ℝ := by
    apply Complex.ofReal_injective
    rw [← R.embed_inner, ← R.embed_inner, he]
  rw [inner_sub_left, h, sub_self]

/-- Every complex OS test splits into real physical states. -/
theorem split_test (f : R.Tests) :
    ∃ x y : H, osEmbed R.data.B f = R.embed x + Complex.I • R.embed y := by
  have he (r : ℝ) (v : R.Perp) :
      R.test (v.val + r • R.Ω) = ((r : ℂ), ComplexPair.mk v 0) := by
    have hm : ⟪R.Ω,v.val + r • R.Ω⟫_ℝ = r := by
      rw [inner_add_right, R.perp_orth, real_inner_smul_right,
        R.vac.inner_vacuum_self, mul_one, zero_add]
    have hc : R.centered (v.val + r • R.Ω) = v := Subtype.ext (by
      change v.val + r • R.Ω - ⟪R.Ω,v.val + r • R.Ω⟫_ℝ • R.Ω = v.val
      rw [hm, add_sub_cancel_right])
    rw [test, hm, hc]
  refine ⟨f.2.re.val + f.1.re • R.Ω, f.2.im.val + f.1.im • R.Ω, ?_⟩
  rw [embed, embed, ← map_smul, ← map_add, he, he]
  apply congrArg (osEmbed R.data.B)
  change f = ((f.1.re : ℂ), ComplexPair.mk f.2.re 0) +
    Complex.I • ((f.1.im : ℂ), ComplexPair.mk f.2.im 0)
  apply Prod.ext
  · apply Complex.ext <;> simp
  · apply ComplexPair.ext <;> simp

theorem embed_total : Dense (Submodule.span ℂ (Set.range R.embed) : Set (OSHilbert R.data.B)) := by
  refine (osEmbed_denseRange R.data.B).mono ?_
  rintro _ ⟨f,rfl⟩
  obtain ⟨x,y,h⟩ := R.split_test f
  rw [h]
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self x))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self y)))

theorem unbounded_of_small (u : ℕ → H) (hu : ∀ i, ‖u i‖ = 1)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hle : ∀ i, ⟪u i,R.T (u i)⟫_ℝ ≤ b i)
    (C : ℝ) : ∃ v : osHamDomain R.data, C * ‖v.val‖^2 < (⟪v.val,osHam R.data v⟫_ℂ).re := by
  by_contra! h
  have hz := hb.const_mul (Real.exp C)
  rw [mul_zero] at hz
  have he : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto hz (Eventually.of_forall fun i => ?_)
    have hl := osTransfer_lower_of_energy_upper R.data C h (R.embed (u i))
    rw [R.embed_norm, hu, one_pow, R.transfer_one, R.embed_inner, Complex.ofReal_re] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hle i) (Real.exp_pos _).le)
  exact one_pos.not_ge he

end RealStep

end YangMills.OS
