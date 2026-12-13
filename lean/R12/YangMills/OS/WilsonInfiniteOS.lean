import YangMills.OS.OSFaithfulGap
import YangMills.OS.OSKernelCompletion
import YangMills.OS.WilsonLinkReflection

/-!
# Infinite-volume lattice OS reconstruction in 3+1 dimensions

For each subsequential Wilson limit we reconstruct one complex system
by two dense families. Site reflection uses Gauss-invariant boundary
tests. Link reflection allows all half-space tests. The unrestricted
site-reflection transfer has a nonzero kernel, explicitly exhibited
below, so it admits no embedding intertwining it with continuous OS time.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory TwoSided
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096

namespace Thermo
variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (A : Reconstruction μ H) (L : Limit hb φ μ)

namespace Reconstruction

/-- The discrete spatial action also acts faithfully before restriction
to the physical subspace. -/
def fullAction (L : Limit hb φ μ) : DenseTranslations A.j (Lattice 3) where
  dense := A.dense
  act := shiftTest
  zero f := ContinuousMap.ext fun p => by simp [shiftTest]
  add a b f := ContinuousMap.ext fun p => by simp [shiftTest,add_assoc,add_comm b a]
  norm a f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [A.norm_sq,A.norm_sq]
    exact L.spatial a (fun w => f (past w) * f (future w)) (by fun_prop)

theorem full_faithful (hk : 2 ≤ k) :
    Function.Injective (A.fullAction L).V ∧
    (∀ a, (A.fullAction L).V a (A.j 1) = A.j 1) ∧
    (∀ a v, A.T ((A.fullAction L).V a v) = (A.fullAction L).V a (A.T v)) := by
  let V := A.fullAction L
  refine ⟨?_,fun a => V.V_apply a 1,?_⟩
  · intro a b h
    by_contra hn
    obtain ⟨f,_,hm⟩ := A.moved L hk (a-b) (sub_ne_zero.mpr hn)
    have he (v) : V.V (a-b) v = v := by
      change V.V a = V.V b at h
      have add (c d) (w : H) : V.V (c+d) w = V.V c (V.V d w) := V.op_add c d w
      rw [sub_eq_add_neg,add,h,← add,add_neg_cancel]
      exact V.op_zero v
    exact hm ((V.V_apply (a-b) f).symm.trans (he _))
  · intro a v
    refine A.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro f
    rw [(A.fullAction L).V_apply,A.time,A.time,(A.fullAction L).V_apply]
    rfl

include L in
/-- An obstruction on the full site-reflection space, even before imposing
space translation covariance. -/
theorem no_full_intertwiner (hk : 2 ≤ k) {E : Type} [AddCommGroup E] [Module ℂ E] (D : OSData E)
    (i : H → OSHilbert D.B) (hi : Function.Injective i) (h : ∀ v, i (A.T v) = osTransfer D 1 (i v)) :
    False := by
  obtain ⟨f,hf,ht,_⟩ := A.gauge_mode L hk
  apply hf
  apply hi
  apply osTransfer_injective D 1
  rw [← h,← h,ht,map_zero]

include L in
theorem real_projected_pos (hk : 2 ≤ k) :
    0 < ‖projectedTransfer A.transfer A.vac‖ ∧ 0 < ‖projectedTransfer A.T (A.j 1)‖ := by
  have hp : 0 < ‖projectedTransfer A.transfer A.vac‖ := by
    apply norm_pos_iff.mpr
    intro hz
    obtain ⟨f,hf,hm⟩ := A.moved L hk 1 one_ne_zero
    let V := A.geometry L
    let v := A.state ⟨f,hf⟩
    have e (w) : A.transfer w = ⟪A.vac,w⟫_ℝ • A.vac := sub_eq_zero.mp (DFunLike.congr_fun hz w)
    have h : V.U 1 v = v := by
      by_contra hn
      have hh := A.strict L (V.U 1 v - v) (sub_ne_zero.mpr hn)
      have he : ⟪A.vac,V.U 1 v⟫_ℝ = ⟪A.vac,v⟫_ℝ := V.mean 1 v
      rw [map_sub,e,e,he,sub_self,inner_zero_right] at hh
      exact (lt_irrefl _ hh).elim
    exact hm (congrArg Subtype.val (((A.action L).V_apply 1 ⟨f,hf⟩).symm.trans h))
  refine ⟨hp,norm_pos_iff.mpr fun h => hp.ne' (norm_eq_zero.mpr ?_)⟩
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun h v.val

include A L in
/-- The unit spatial plaquette survives at every finite separation. -/
theorem plaquette_pos (n : ℕ) : 0 < connected μ (probe k) n := by
  let f : C(Color k,ℝ) := ⟨traceProbe k,traceProbe_continuous k⟩
  have hc : Central f := by
    intro a g
    change traceProbe k (a*g*a⁻¹) = traceProbe k g
    rw [traceProbe_cyclic,inv_mul_cancel_left]
  let p : physical k := ⟨probe k,loop_physical hc⟩
  have he (m : ℕ) : connected μ (probe k) m = connCorr A.transfer A.vac (A.state p) m := by
    exact (congrArg₂ (fun x y : ℝ => x-y^2) (A.state_pair p p m) (A.mean_eq p.val)).symm
  rw [he]
  refine A.vac_transfer.connCorr_pos (A.strict L) _ (fun c h => ?_) n
  have hp := L.nontrivial
  rw [he,connCorr,pow_zero,ContinuousLinearMap.one_apply,h,real_inner_smul_left,
    real_inner_smul_right,A.vac_transfer.inner_vacuum_self] at hp
  nlinarith

end Reconstruction

local notation "S" => A.system L
local notation "D" => SpatialOSData.toOSData (A.system L)
local notation "K" => OSHilbert (OSData.B D)
local notation "Ω" => osVacuum D
local notation "T" => osTransfer D 1

theorem Reconstruction.site_completion :
    ∃ B : SchwingerPosData (physical k),
      B.K = (fun f g => (reflected μ f.val g.val 0 : ℂ)) ∧
      ∃ U : B.Hilbert ≃ₗᵢ[ℂ] K, ∀ f, U (B.vec f) = A.J L f := by
  refine SchwingerPosData.completion _ (A.J L) (fun f g => ?_) (A.total L)
  simpa only [Nat.cast_zero,osTransfer_zero,ContinuousLinearMap.one_apply] using
    A.matrix_element L f g 0

theorem Reconstruction.link_completion :
    ∃ B : SchwingerPosData (Test k), B.K = (fun f g => (reflected μ f g 1 : ℂ)) ∧
      ∃ U : B.Hilbert ≃ₗᵢ[ℂ] K, ∀ f, U (B.vec f) = A.link L f := by
  refine SchwingerPosData.completion _ (A.link L) (fun f g => ?_) (A.link_total L)
  simpa only [Nat.cast_zero,osTransfer_zero,ContinuousLinearMap.one_apply] using
    A.link_pair L f g 0

/-- Both reflection planes give the same physical Hilbert space.
The field `massive` includes the self-adjoint unbounded generator,
its exact domain, the strong derivative with sign −iH, and the gap. -/
structure InfiniteOS : Prop where
  support : A.spaceᗮ = A.T.ker
  closure_range : A.T.range.topologicalClosure = A.space
  gauge_mode : ∃ f : Test k, A.j f ≠ 0 ∧ A.T (A.j f) = 0 ∧
    ∃ g : physical k, g ≠ 0 ∧ A.state g = 0
  full_faithful : Function.Injective (A.fullAction L).V
  real_pos : 0 < ‖projectedTransfer A.transfer A.vac‖ ∧ 0 < ‖projectedTransfer A.T (A.j 1)‖
  plaquette_pos : ∀ n : ℕ, 0 < connected μ (probe k) n
  site_completion : ∃ B : SchwingerPosData (physical k),
    B.K = (fun f g => (reflected μ f.val g.val 0 : ℂ)) ∧
    ∃ U : B.Hilbert ≃ₗᵢ[ℂ] K, ∀ f, U (B.vec f) = A.J L f
  link_completion : ∃ B : SchwingerPosData (Test k), B.K = (fun f g => (reflected μ f g 1 : ℂ)) ∧
    ∃ U : B.Hilbert ≃ₗᵢ[ℂ] K, ∀ f, U (B.vec f) = A.link L f
  total : Dense (Submodule.span ℂ (Set.range (A.J L)) : Set K)
  quotient : ∀ f g : physical k,
    A.J L f = A.J L g ↔ reflected μ (f.val - g.val) (f.val - g.val) 0 = 0
  vacuum : A.J L (unitTest k) = Ω
  matrix_element : ∀ f g : physical k, ∀ n : ℕ,
    ⟪A.J L f,osTransfer D n (A.J L g)⟫_ℂ = (reflected μ f.val g.val n : ℂ)
  translation : ∀ a f, (S).V a (A.J L f) = A.J L (shift a f)
  delay : ∀ f, T (A.J L f) = A.J L (delayOne f)
  link_total : Dense (Submodule.span ℂ (Set.range (A.link L)) : Set K)
  link_null : ∀ f g, A.link L f = A.link L g ↔ reflected μ (f-g) (f-g) 1 = 0
  link_vac : A.link L 1 = Ω
  link_pair : ∀ f g, ∀ n : ℕ,
    ⟪A.link L f,osTransfer D n (A.link L g)⟫_ℂ = (reflected μ f g (n+1) : ℂ)
  link_shift : ∀ a f, (S).V a (A.link L f) = A.link L (shiftTest a f)
  link_later : ∀ f, T (A.link L f) = A.link L (later f)
  faithful : Function.Injective (S).V
  fixed : ∀ v : K, T v = v ↔ v = ⟪Ω,v⟫_ℂ • Ω
  selfAdjoint : IsSelfAdjoint T
  positive : 0 ≤ T
  injective : Function.Injective T
  contraction : ‖T‖ ≤ 1
  gap : 0 < ‖projectedTransferC T Ω‖ ∧ ‖projectedTransferC T Ω‖ ≤ 1/2
  massive : SpatialMassGap (S) (Real.log 2)

theorem Reconstruction.infiniteOS (hk : 2 ≤ k) : InfiniteOS A L :=
  ⟨A.support L,A.closure_range L,A.gauge_mode L hk,(A.full_faithful L hk).1,A.real_projected_pos L hk,
    A.plaquette_pos L,A.site_completion L,A.link_completion L,
    A.total L,A.quotient L,A.vacuum L,A.matrix_element L,A.translation L,A.later_test L,
    A.link_total L,A.link_null L,A.link_vac L,A.link_pair L,A.link_shift L,A.link_later L,
    A.faithful L hk,(S).fixed_iff (A.clustering L),osTransfer_isSelfAdjoint D 1,
    osTransfer_nonneg D 1,osTransfer_injective D 1,osTransfer_norm_le_one D 1,
    ⟨(S).projected_pos (A.faithful L hk),(S).one_bound (A.clustering L)⟩,A.massive L hk⟩

theorem Limit.infiniteOS (hk : 2 ≤ k) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (A : Reconstruction μ H), InfiniteOS A L := by
  obtain ⟨H,ng,ip,cs,j,t,hd,hg,ht,he,_⟩ := L.massive.reconstruct
  let A : Reconstruction μ H := ⟨j,t,hd,hg,ht,he⟩
  exact ⟨H,ng,ip,cs,A,A.infiniteOS L hk⟩

end Thermo

open Thermo

/-- Strong coupling, fixed lattice spacing, and a common spatial
subsequence for the measure and all the reconstructed correlations. -/
theorem sun_3d_infinite_os {k : ℕ} [NeZero k] {β : ℝ}
    (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < Real.log 2 ∧ ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Config k)) (L : Limit hb φ μ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (A : Reconstruction μ H), InfiniteOS A L := by
  obtain ⟨h,φ,μ,L,_⟩ := sun_3d_thermo_limit hk hb hw
  exact ⟨h,φ,μ,L,L.infiniteOS hk⟩

end YangMills.OS.SpatialGraph
