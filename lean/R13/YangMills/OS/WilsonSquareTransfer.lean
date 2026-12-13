import YangMills.OS.WilsonSquareSlice
import YangMills.OS.SliceStrict
import YangMills.OS.SliceGround

/-!
# Physical transfer gap on a spatial Wilson square

The operator on the full real invariant space is normalized by its
Perron eigenvalue. The normalized ground state is positive and nonconstant.
The strict lower bound on the projected norm follows by applying strict
quadratic positivity to the fluctuation of the constant function.
-/

noncomputable section
namespace YangMills.OS.WilsonSlab.Cube
open MeasureTheory Slice
open scoped RealInnerProductSpace WilsonCylinder
variable {k : ℕ} [NeZero k] {β : ℝ}

theorem ground_exists (k : ℕ) [NeZero k] (hb : 0 ≤ β) :
    Nonempty (Ground (μ k) (invariant k) (wilson k β)) := by
  have B := wilson_bounds k hb
  obtain ⟨h,r,hm,hp,hr,hu,he⟩ := B.perron (μ k) 1 (invariant k) (invariant_closed k)
    (invariant_one k) (wilson_stable β)
  exact ⟨⟨⟨h,hm⟩,r,hp,hr,hu,he,wilson_symm k β,
    fun p => B.pos.le.trans (B.range p).1, wilson_stable β⟩⟩

def ground (k : ℕ) [NeZero k] (hb : 0 ≤ β) := Classical.choice (ground_exists k hb)

abbrev transfer (k : ℕ) [NeZero k] (hb : 0 ≤ β) : Hilbert k →L[ℝ] Hilbert k :=
  (ground k hb).transfer

abbrev vacuum (k : ℕ) [NeZero k] (hb : 0 ≤ β) : Hilbert k := (ground k hb).vacuum

theorem sun_square_vacuum_varies (hk : 2 ≤ k) (hb : 0 < β) :
    ∃ x y, (ground k hb.le).ψ.val x ≠ (ground k hb.le).ψ.val y := by
  let G := ground k hb.le
  by_contra! h
  have eq (x : SliceLinks k) : mass k β x = G.eigenvalue := by
    have e := congrArg (fun f : C(SliceLinks k, ℝ) => f x) G.eigen
    change step (μ k) (wilson k β) G.ψ.val x = G.eigenvalue * G.ψ.val x at e
    rw [step_apply] at e
    have hc (y : SliceLinks k) : G.ψ.val y = G.ψ.val x := h y x
    conv_lhs at e => arg 2; ext y; rw [hc y]
    rw [integral_mul_const] at e
    exact mul_right_cancel₀ (G.pos x).ne' e
  obtain ⟨x,y,hxy⟩ := sun_square_mass_varies hk hb
  exact hxy.ne ((eq x).trans (eq y).symm)

theorem sun_square_strict_positive (k : ℕ) [NeZero k] (hb : 0 < β)
    (v : Hilbert k) (hv : v ≠ 0) : 0 < ⟪v,transfer k hb.le v⟫ := by
  have ht : 0 < β / k := div_pos hb (by exact_mod_cast NeZero.pos k)
  let G := ground k hb.le
  refine strict_of_gram (μ k) coordLink ht (coord_separates k) (dressing k β)
    (dressing_pos β) G.transfer (inv_pos.mpr G.scale_pos) ?_ v hv
  intro f
  rw [G.matrix_element]
  erw [pair_rankOne (μ k) f.val (dressing k β) (kinetic k β)]
  rfl

theorem center_orthogonal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (ht : VacuumTransfer T Ω) (u : H) :
    ⟪Ω,u - ⟪Ω,u⟫ • Ω⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, ht.inner_vacuum_self, mul_one, sub_self]

theorem projected_pos (hk : 2 ≤ k) (hb : 0 < β) :
    0 < ‖projectedTransfer (transfer k hb.le) (vacuum k hb.le)‖ := by
  let G := ground k hb.le
  let u := state (μ k) (invariant k) ⟨1,invariant_one k⟩
  let c := ⟪G.vacuum,u⟫
  let v := u - c • G.vacuum
  have ho : ⟪G.vacuum,v⟫ = 0 := center_orthogonal G.vacuum_transfer u
  have hv : v ≠ 0 := by
    intro hz
    have ee : u = c • G.vacuum := sub_eq_zero.mp hz
    have eq : inc (μ k) 1 = inc (μ k) (c • G.ψ.val) := by
      rw [map_smul]
      exact congrArg Subtype.val ee
    have he := ContinuousMap.toLp_injective (μ k) (𝕜 := ℝ) eq
    have hc (x : SliceLinks k) : 1 = c * G.ψ.val x :=
      congrArg (fun f : C(SliceLinks k, ℝ) => f x) he
    obtain ⟨x,y,hne⟩ := sun_square_vacuum_varies hk hb
    have hn : c ≠ 0 := by
      intro h
      have hh := hc x
      rw [h,zero_mul] at hh
      exact one_ne_zero hh
    exact hne (mul_left_cancel₀ hn ((hc x).symm.trans (hc y)))
  exact WilsonCylinder.projected_norm_pos G.transfer ho (sun_square_strict_positive k hb v hv)

theorem square_bound (k : ℕ) [NeZero k] (hb : 0 ≤ β) :
    ‖projectedTransfer (transfer k hb) (vacuum k hb)‖ ≤ 1 - Real.exp (-8*β) := by
  have h := (ground k hb).gap (kinetic_bounds k hb) ⟨dressing k β,dressing_invariant k β⟩
    (dressing_pos β) rfl
  rw [← Real.exp_sub, show -4*β - 4*β = -8*β by ring] at h
  exact h

/-- On the fixed open square the contraction factor uses only the
kinetic bounds exp(±4β). Strict positivity is a quadratic-form statement
on every nonzero vector, with no uniform lower bound asserted. -/
theorem sun_square_strict_gap (hk : 2 ≤ k) (hb : 0 < β) :
    VacuumTransfer (transfer k hb.le) (vacuum k hb.le) ∧
    (transfer k hb.le).adjoint = transfer k hb.le ∧
    (transfer k hb.le).IsPositive ∧
    (∀ v, v ≠ 0 → 0 < ⟪v,transfer k hb.le v⟫) ∧
    0 < ‖projectedTransfer (transfer k hb.le) (vacuum k hb.le)‖ ∧
    ‖projectedTransfer (transfer k hb.le) (vacuum k hb.le)‖ ≤ 1 - Real.exp (-8*β) ∧
    1 - Real.exp (-8*β) < 1 := by
  have ht := (ground k hb.le).vacuum_transfer
  refine ⟨ht, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ht.symm, ?_,
    sun_square_strict_positive k hb, projected_pos hk hb, square_bound k hb.le,
    sub_lt_self _ (Real.exp_pos _)⟩
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨ht.symm, fun v => ?_⟩
  rw [real_inner_comm]
  by_cases hv : v = 0
  · simp [hv]
  · exact (sun_square_strict_positive k hb v hv).le

theorem square_clustering (hb : 0 ≤ β) (v : Hilbert k) (n : ℕ) :
    |connCorr (transfer k hb) (vacuum k hb) v n| ≤ ‖v‖^2 * (1 - Real.exp (-8*β))^n :=
  clustering_of_gap (ground k hb).vacuum_transfer (square_bound k hb) v n

section Powers
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def remainder (T : H →L[ℝ] H) (Ω : H) (n : ℕ) := T ^ n - vacuumProjection Ω

theorem remainder_bound {T : H →L[ℝ] H} {Ω : H} (ht : VacuumTransfer T Ω)
    {r : ℝ} (hg : ‖projectedTransfer T Ω‖ ≤ r) (n : ℕ) :
    ‖remainder T Ω (n+1)‖ ≤ r^(n+1) := by
  have he : remainder T Ω (n+1) = projectedTransfer T Ω ^ (n+1) :=
    ContinuousLinearMap.ext fun v => (ht.projected_pow_succ v n).symm
  rw [he]
  exact (norm_pow_le' _ n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hg _)

end Powers

theorem square_powers (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) :
    ‖remainder (transfer k hb) (vacuum k hb) (n+1)‖ ≤ (1 - Real.exp (-8*β))^(n+1) :=
  remainder_bound (ground k hb).vacuum_transfer (square_bound k hb) n

end YangMills.OS.WilsonSlab.Cube
