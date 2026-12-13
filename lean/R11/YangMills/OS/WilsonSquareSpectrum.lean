import YangMills.OS.WilsonSquareTransfer

/-!
# The real spectrum and simplicity of the vacuum

Away from 1, an explicit rank-one correction to the resolvent problem
reduces the spectral bound to the projected norm. No compact-operator
spectral decomposition is needed.
-/

noncomputable section
namespace YangMills.OS
open scoped RealInnerProductSpace

namespace VacuumTransfer
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (ht : VacuumTransfer T Ω)
include ht

theorem fixed_line (hg : ‖projectedTransfer T Ω‖ < 1) (v : H) :
    T v = v ↔ v = ⟪Ω,v⟫ • Ω := by
  constructor
  · intro h
    let w := v - ⟪Ω,v⟫ • Ω
    have hw : projectedTransfer T Ω w = w := by
      unfold w
      rw [map_sub, map_smul, ht.projected_vacuum, smul_zero, sub_zero, projectedTransfer_apply, h]
    by_contra hn
    have hp : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    exact (lt_irrefl ‖w‖) (calc
      ‖w‖ = ‖projectedTransfer T Ω w‖ := by rw [hw]
      _ ≤ ‖projectedTransfer T Ω‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ < ‖w‖ := mul_lt_of_lt_one_left hp hg)
  · intro h
    exact (congrArg T h).trans (by rw [map_smul, ht.fix]; exact h.symm)

variable [CompleteSpace H]

theorem one_mem_spectrum : 1 ∈ spectrum ℝ T := by
  by_contra h
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp (spectrum.notMem_iff.mp h)).1
  have he : Ω = 0 := hi (by simp [ht.fix])
  exact one_ne_zero (ht.unit.symm.trans (by rw [he, norm_zero]))

omit [CompleteSpace H] in
theorem mem_projected {a : ℝ} (ha : a ∈ spectrum ℝ T) (hn : a ≠ 1) :
    a ∈ spectrum ℝ (projectedTransfer T Ω) := by
  let P := vacuumProjection Ω
  let A := algebraMap ℝ (H →L[ℝ] H) a - T
  let B := 1 + (a-1)⁻¹ • P
  have hl : T * P = P := by
    ext v
    simp [P,ht.fix]
  have hr : P * T = P := by
    ext v
    simp [P,← ht.symm Ω v,ht.fix]
  have left : A * P = (a-1) • P := by
    rw [show A = a • (1 : H →L[ℝ] H) - T by rw [← Algebra.algebraMap_eq_smul_one],
      sub_mul, hl, smul_mul_assoc, one_mul, sub_smul, one_smul]
  have right : P * A = (a-1) • P := by
    rw [show A = a • (1 : H →L[ℝ] H) - T by rw [← Algebra.algebraMap_eq_smul_one],
      mul_sub, hr, mul_smul_comm, mul_one, sub_smul, one_smul]
  have hc : Commute A B := by
    change A * (1 + (a-1)⁻¹ • P) = (1 + (a-1)⁻¹ • P) * A
    rw [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, left, right]
  have eq : A * B = algebraMap ℝ (H →L[ℝ] H) a - projectedTransfer T Ω := by
    unfold B
    rw [mul_add, mul_one, mul_smul_comm, left, inv_smul_smul₀ (sub_ne_zero.mpr hn)]
    unfold A P projectedTransfer
    abel
  by_contra h
  have hu := spectrum.notMem_iff.mp h
  rw [← eq] at hu
  exact (spectrum.notMem_iff.mpr (hc.isUnit_mul_iff.mp hu).1) ha

theorem spectrum_gap (hp : T.IsPositive) {r : ℝ} (hg : ‖projectedTransfer T Ω‖ ≤ r) :
    1 ∈ spectrum ℝ T ∧ ∀ a ∈ spectrum ℝ T, a = 1 ∨ a ∈ Set.Icc 0 r := by
  refine ⟨ht.one_mem_spectrum,fun a ha => or_iff_not_imp_left.mpr fun hn => ?_⟩
  have h := Hankel.spectrum_bound hg a (ht.mem_projected ha hn)
  exact ⟨SpectrumRestricts.nnreal_iff.mp hp.spectrumRestricts a ha, (le_abs_self a).trans h⟩

end VacuumTransfer

namespace WilsonSlab.Cube
open scoped WilsonCylinder
variable {k : ℕ} [NeZero k] {β : ℝ}

theorem sun_square_spectrum (hk : 2 ≤ k) (hb : 0 < β) :
    1 ∈ spectrum ℝ (transfer k hb.le) ∧
    (∀ a ∈ spectrum ℝ (transfer k hb.le), a = 1 ∨ a ∈ Set.Icc 0 (1 - Real.exp (-8*β))) ∧
    (∀ v, transfer k hb.le v = v ↔ v = ⟪vacuum k hb.le,v⟫ • vacuum k hb.le) := by
  obtain ⟨ht,_,hp,_,_,hg,hr⟩ := sun_square_strict_gap hk hb
  obtain ⟨h₁,h₂⟩ := ht.spectrum_gap hp hg
  exact ⟨h₁,h₂,ht.fixed_line (hg.trans_lt hr)⟩

end WilsonSlab.Cube
end YangMills.OS
