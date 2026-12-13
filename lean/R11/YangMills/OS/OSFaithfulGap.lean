import YangMills.OS.OSSpatialMassGap

/-! # The one-step gap for a faithful spatial OS action -/

noncomputable section
namespace YangMills.OS.SpatialOSData
open scoped InnerProductSpace
variable {A : Type} [AddCommGroup A] [Module ℂ A] (S : SpatialOSData A 3)
local notation "D" => S.toOSData
local notation "Ω" => osVacuum S.toOSData

theorem projected_pos (h : Function.Injective S.V) :
    0 < ‖projectedTransferC (osTransfer D 1) Ω‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have he (v : OSHilbert S.B) : osTransfer D 1 v = ⟪Ω,v⟫_ℂ • Ω :=
    sub_eq_zero.mp (DFunLike.congr_fun hz v)
  have hc : S.V 1 = S.V 0 := by
    ext v
    apply osTransfer_injective D 1
    rw [S.zero,he,he,S.vacuum_component]
  exact one_ne_zero (h hc)

theorem one_bound (hc : OSExpClustering D (Real.log 2)) :
    ‖projectedTransferC (osTransfer D 1) Ω‖ ≤ 1/2 := by
  simpa only [NNReal.coe_one,mul_one,Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2),
    one_div] using osTransfer_projected_norm_le hc 1

theorem fixed_iff (hc : OSExpClustering D (Real.log 2)) (v : OSHilbert S.B) :
    osTransfer D 1 v = v ↔ v = ⟪Ω,v⟫_ℂ • Ω := by
  constructor
  · intro h
    let w := v - ⟪Ω,v⟫_ℂ • Ω
    have hw : projectedTransferC (osTransfer D 1) Ω w = w := by
      have ho : ⟪Ω,w⟫_ℂ = 0 := by
        rw [show w = v - _ from rfl,inner_sub_right,inner_smul_right,
          inner_osVacuum_self,mul_one,sub_self]
      rw [projectedTransferC_apply,ho,zero_smul,sub_zero]
      unfold w
      rw [map_sub,map_smul,h,osTransfer_vac]
    have hb := (projectedTransferC (osTransfer D 1) Ω).le_opNorm w
    rw [hw] at hb
    have hz : ‖w‖ = 0 := by
      linarith [mul_le_mul_of_nonneg_right (S.one_bound hc) (norm_nonneg w), norm_nonneg w]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · intro he
    exact (osTransfer_vacuum_unique_of_expClustering hc v).mpr
      (Submodule.mem_span_singleton.mpr ⟨_,he.symm⟩) 1

end YangMills.OS.SpatialOSData
