import YangMills.OS.DenseTranslations
import YangMills.OS.OSRealStep
import YangMills.OS.OSSpatial

/-!
# Transporting real spatial symmetries to the OS completion

Restrict to the vacuum complement, complexify the restriction and leave the
vacuum coefficient untouched. Commutation at one step implies commutation
at every positive time by the OS holomorphic functional calculus.
-/

noncomputable section
namespace YangMills.OS.RealStep
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : ℝ} {d : ℕ}

structure Translations (R : RealStep H q) (d : ℕ) where
  U : Lattice d → H ≃ₗᵢ[ℝ] H
  zero : ∀ v, U 0 v = v
  add : ∀ a b v, U (a+b) v = U a (U b v)
  fixed : ∀ a, U a R.Ω = R.Ω
  comm : ∀ a v, R.T (U a v) = U a (R.T v)

namespace Translations
variable {R : RealStep H q} (S : R.Translations d)

theorem mean (a : Lattice d) (x : H) : ⟪R.Ω,S.U a x⟫_ℝ = ⟪R.Ω,x⟫_ℝ := by
  simpa only [S.fixed] using (S.U a).inner_map_map R.Ω x

def onPerp (a : Lattice d) : R.Perp →L[ℝ] R.Perp :=
  ((S.U a).toLinearIsometry.toContinuousLinearMap.comp (ℝ ∙ R.Ω)ᗮ.subtypeL).codRestrict _
    fun x => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((S.mean a x.val).trans (R.perp_orth x))

theorem onPerp_inner (a : Lattice d) (x y : R.Perp) :
    ⟪S.onPerp a x,S.onPerp a y⟫_ℝ = ⟪x,y⟫_ℝ := (S.U a).inner_map_map x.val y.val

def act (a : Lattice d) : R.Tests →ₗ[ℂ] R.Tests :=
  LinearMap.prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (ComplexPair.liftLin (S.onPerp a))

theorem act_apply (a : Lattice d) (x : R.Tests) :
    S.act a x = (x.1, ComplexPair.mk (S.onPerp a x.2.re) (S.onPerp a x.2.im)) := rfl

theorem act_test (a : Lattice d) (x : H) : S.act a (R.test x) = R.test (S.U a x) := by
  have hc : S.onPerp a (R.centered x) = R.centered (S.U a x) := by
    apply Subtype.ext
    change S.U a (x - ⟪R.Ω,x⟫_ℝ • R.Ω) = S.U a x - ⟪R.Ω,S.U a x⟫_ℝ • R.Ω
    rw [map_sub, map_smul, S.fixed, S.mean]
  simp only [act_apply, test, ComplexPair.re_mk, ComplexPair.im_mk, hc, map_zero, S.mean]

variable [CompleteSpace H]
attribute [local instance] RealStep.perpComplete

def dense : DenseTranslations (osEmbed R.data.B) (Lattice d) where
  dense := osEmbed_denseRange _
  act := S.act
  zero x := by
    rw [act_apply]
    exact Prod.ext rfl (ComplexPair.ext (Subtype.ext (S.zero _)) (Subtype.ext (S.zero _)))
  add a b x := by
    simp only [act_apply, ComplexPair.re_mk, ComplexPair.im_mk]
    exact Prod.ext rfl (ComplexPair.ext (Subtype.ext (S.add a b _)) (Subtype.ext (S.add a b _)))
  norm a x := by
    rw [osEmbed_norm, osEmbed_norm]
    change Real.sqrt (((GappedStep.form _).form (S.act a x) (S.act a x)).re) =
      Real.sqrt (((GappedStep.form _).form x x).re)
    simp only [GappedStep.form, act_apply, ComplexPair.inner_eq, ComplexPair.re_mk,
      ComplexPair.im_mk, S.onPerp_inner]

theorem transfer_one (a : Lattice d) (v : OSHilbert R.data.B) :
    osTransfer R.data 1 (S.dense.V a v) = S.dense.V a (osTransfer R.data 1 v) := by
  refine (osEmbed_denseRange R.data.B).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [S.dense.V_apply, osTransfer_embed, osTransfer_embed, S.dense.V_apply]
  apply congrArg (osEmbed R.data.B)
  change R.step.shift 1 (S.act a f) = S.act a (R.step.shift 1 f)
  rw [GappedStep.shift_apply, GappedStep.shift_apply, show R.step.power 1 = R.step.Q by
    simpa using R.step.power_nat 1]
  have hc (x : R.Perp) : R.fluctuation (S.onPerp a x) = S.onPerp a (R.fluctuation x) :=
    Subtype.ext (S.comm a x.val)
  simp only [act_apply, step, ComplexPair.lift_apply, ComplexPair.re_mk, ComplexPair.im_mk]
  exact Prod.ext rfl (congrArg₂ ComplexPair.mk (hc f.2.re) (hc f.2.im))

def spatial : SpatialOSData R.Tests d where
  toOSData := R.data
  V := S.dense.V
  zero := S.dense.op_zero
  add := S.dense.op_add
  vac_fixed a := by
    rw [← R.embed_vac, embed, S.dense.V_apply]
    change osEmbed R.data.B (S.act a (R.test R.Ω)) = _
    rw [S.act_test, S.fixed]
  transfer a t v := by
    rcases eq_or_lt_of_le (zero_le t) with h | h
    · rw [← h, osTransfer_zero]
      rfl
    rw [← osHolomorphicSemigroup_ofNNReal R.data h]
    have hc : Commute (osTransfer R.data 1) (S.dense.V a).toLinearIsometry.toContinuousLinearMap :=
      ContinuousLinearMap.ext (S.transfer_one a)
    exact DFunLike.congr_fun
      ((osTransfer_isSelfAdjoint R.data 1).commute_cfc hc (cpowKernelC (t : ℝ))).eq v

theorem spatial_embed (a : Lattice d) (x : H) :
    S.spatial.V a (R.embed x) = R.embed (S.U a x) :=
  (S.dense.V_apply a (R.test x)).trans (congrArg (osEmbed R.data.B) (S.act_test a x))

end Translations
end YangMills.OS.RealStep
