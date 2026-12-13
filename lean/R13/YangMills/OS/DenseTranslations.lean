import Mathlib

/-!
# Extending translations on a dense family of tests

The map from tests may have a kernel. The norm equality suffices both to
descend through that kernel and to extend to the completed space.
-/

noncomputable section
namespace YangMills.OS

structure DenseTranslations {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A H : Type*} [AddCommGroup A] [Module 𝕜 A]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (e : A →ₗ[𝕜] H) (I : Type*) [AddGroup I] where
  dense : DenseRange e
  act : I → A →ₗ[𝕜] A
  zero : ∀ x, act 0 x = x
  add : ∀ a b x, act (a + b) x = act a (act b x)
  norm : ∀ a x, ‖e (act a x)‖ = ‖e x‖

namespace DenseTranslations

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A H I : Type*} [AddCommGroup A] [Module 𝕜 A]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
    [AddGroup I] {e : A →ₗ[𝕜] H} (D : DenseTranslations e I)

def op (a : I) := (e.comp (D.act a)).extendOfNorm e

theorem op_apply (a : I) (x : A) : D.op a (e x) = e (D.act a x) :=
  LinearMap.extendOfNorm_eq (f := e.comp (D.act a)) D.dense
    ⟨1, fun y => by rw [LinearMap.comp_apply, D.norm, one_mul]⟩ x

theorem op_zero (v : H) : D.op 0 v = v := by
  refine D.dense.induction_on v (isClosed_eq (by fun_prop) continuous_id) ?_
  intro x
  rw [D.op_apply, D.zero]

theorem op_add (a b : I) (v : H) : D.op (a+b) v = D.op a (D.op b v) := by
  refine D.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [D.op_apply, D.op_apply, D.op_apply, D.add]

def V (a : I) : H ≃ₗᵢ[𝕜] H where
  toLinearMap := (D.op a).toLinearMap
  invFun := D.op (-a)
  left_inv v := by
    change D.op (-a) (D.op a v) = v
    rw [← D.op_add, neg_add_cancel, D.op_zero]
  right_inv v := by
    change D.op a (D.op (-a) v) = v
    rw [← D.op_add, add_neg_cancel, D.op_zero]
  norm_map' v := by
    change ‖D.op a v‖ = ‖v‖
    refine D.dense.induction_on v (isClosed_eq (by fun_prop) continuous_norm) ?_
    intro x
    rw [D.op_apply, D.norm]

theorem V_apply (a : I) (x : A) : D.V a (e x) = e (D.act a x) := D.op_apply a x

end DenseTranslations
end YangMills.OS
