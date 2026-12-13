import YangMills.OS.OSJointCluster
import YangMills.OS.WilsonMixing
import YangMills.OS.WilsonOSPair

/-!
# Cluster decomposition for the infinite-volume OS system

The weak limit is the vacuum projection whenever space and nonnegative
Euclidean time jointly escape to infinity. In particular every nonzero
lattice translation has only vacuum eigenvectors.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096

def jointLength (a : Lattice 3) (t : NNReal) : ℝ :=
  ((∑ j, (a j).natAbs : ℕ) : ℝ) + t

theorem floor_escape {ι : Type} {l : Filter ι} {a : ι → Lattice 3} {t : ι → NNReal}
    (h : Tendsto (fun i => jointLength (a i) (t i)) l atTop) :
    Tendsto (fun i => length₁ (a i,↑⌊t i⌋₊)) l atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [h.eventually (eventually_ge_atTop ((n : ℝ) + 1))] with i hi
  have ht : (t i : ℝ) < (⌊t i⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (t i)
  simp only [length₁,Int.natAbs_natCast]
  unfold jointLength at hi
  exact_mod_cast (show (n : ℝ) ≤ ((∑ j, (a i j).natAbs : ℕ) : ℝ) + (⌊t i⌋₊ : ℝ) by linarith)

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] (S : SpatialOSData E 3)

local notation "K" => OSHilbert S.B
local notation "Ω" => osVacuum S.toOSData

def JointClustering : Prop :=
  ∀ {ι : Type} {l : Filter ι} (a : ι → Lattice 3) (t : ι → NNReal),
    Tendsto (fun i => jointLength (a i) (t i)) l atTop →
      ∀ x y : K, Tendsto (fun i => ⟪x,S.euclidean (a i,t i) y⟫_ℂ) l
        (𝓝 (⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ))

theorem ray_escape {a : Lattice 3} (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => jointLength (n • a) 0) atTop atTop := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  simp only [jointLength,NNReal.coe_zero,add_zero]
  have e : n ≤ ((n • a) j).natAbs := by
    simp only [Pi.smul_apply,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hj)
  exact_mod_cast e.trans (Finset.single_le_sum (f := fun i => ((n • a) i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

variable {S}

theorem JointClustering.spatial_eigen (hc : JointClustering S) {a : Lattice 3} (ha : a ≠ 0)
    {v : K} {c : ℂ} (hv : S.V a v = c • v) : v = ⟪Ω,v⟫_ℂ • Ω := by
  let w := v - ⟪Ω,v⟫_ℂ • Ω
  have hw : ⟪Ω,w⟫_ℂ = 0 := by
    unfold w
    rw [inner_sub_right,inner_smul_right,inner_osVacuum_self,mul_one,sub_self]
  have e : S.V a w = c • w := by
    have hm := S.vacuum_component a v
    rw [hv,inner_smul_right] at hm
    simp only [w,map_sub,map_smul,S.vac_fixed,hv,smul_sub,smul_smul,hm]
  apply sub_eq_zero.mp
  change w = 0
  by_contra hn
  have hu : ‖c‖ = 1 := by
    have h := congrArg norm e
    rw [LinearIsometryEquiv.norm_map,norm_smul] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) (h.symm.trans (one_mul _).symm)
  have he (n : ℕ) : S.V (n • a) w = (c^n) • w := by
    induction n with
    | zero => simp [S.zero]
    | succ n ih => rw [succ_nsmul,S.add,e,map_smul,ih,smul_smul,pow_succ']
  have ht := (hc (fun n : ℕ => n • a) (fun _ => 0) (ray_escape ha) w w).norm
  have h0 : Tendsto (fun _ : ℕ => ‖⟪w,w⟫_ℂ‖) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ‖⟪w,S.V (n • a) (osTransfer S.toOSData 0 w)⟫_ℂ‖)
      atTop (𝓝 ‖⟪w,Ω⟫_ℂ * ⟪Ω,w⟫_ℂ‖) at ht
    simpa only [osTransfer_zero,ContinuousLinearMap.one_apply,he,inner_smul_right,
      norm_mul,norm_pow,hu,one_pow,one_mul,hw,mul_zero,norm_zero] using ht
  exact hn ((inner_self_eq_zero (𝕜 := ℂ)).mp (norm_eq_zero.mp
    (tendsto_nhds_unique tendsto_const_nhds h0)))

end

namespace Reconstruction

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (A : Reconstruction μ H) (L : Limit hb φ μ)

theorem joint_clustering (hw : β ≤ Real.log (393/392) / 4) :
    JointClustering (A.system L) := by
  intro ι l a t h
  apply (A.system L).cluster_fractional a t
  apply (A.system L).cluster_of_total _ (A.J L) (A.total L)
  intro f g
  simp only [A.joint_pair,A.vacuum_left,A.vacuum_right,← Complex.ofReal_mul]
  exact (Complex.continuous_ofReal.tendsto _).comp
    (L.dlr.mixing hb hw (z := fun i => (a i,↑⌊t i⌋₊)) (floor_escape h)
      (pastTest f.val) (futureTest g.val))

end Reconstruction
end YangMills.OS.SpatialGraph.Thermo
