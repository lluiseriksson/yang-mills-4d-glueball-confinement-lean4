import YangMills.OS.WilsonGaugeNull
import YangMills.OS.WilsonLimitStrict

/-!
# Space and continuous time on the infinite-volume OS completion

The same real physical states embed with dense complex span. Their
integer-time matrix elements include the zero-time reflected form.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096

namespace RealStep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {q : ℝ} (R : RealStep H q)

def inclusion : H →ₗᵢ[ℝ] OSHilbert R.data.B where
  toFun := R.embed
  map_add' x y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
      R.embed_inner,Complex.ofReal_add]
    ring
  map_smul' c x := by
    haveI := osHilbert_isScalarTower R.data.B
    exact (R.embed_smul c x).trans (algebraMap_smul ℂ c (R.embed x))
  norm_map' := R.embed_norm

theorem inclusion_total {E : Type} (j : E → H) (hj : DenseRange j) :
    Dense (Submodule.span ℂ (Set.range (R.inclusion ∘ j)) : Set (OSHilbert R.data.B)) := by
  let K := Submodule.span ℂ (Set.range (R.inclusion ∘ j))
  have h : Submodule.span ℂ (Set.range R.embed) ≤ K.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change R.inclusion x ∈ K.topologicalClosure
    refine hj.induction_on x (K.isClosed_topologicalClosure.preimage R.inclusion.continuous) ?_
    intro z
    exact K.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self z))
  intro v
  exact K.isClosed_topologicalClosure.closure_subset_iff.mpr h (R.embed_total v)

end RealStep

namespace SpatialGraph.Thermo
variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def shift (a : Lattice 3) : physical k →ₗ[ℝ] physical k :=
  ((shiftTest a).comp (physical k).subtype).codRestrict _ fun f => physical_shift a f.property

def delayOne : physical k →ₗ[ℝ] physical k :=
  (later.comp (physical k).subtype).codRestrict _ fun f => physical_later f.val

def unitTest (k : ℕ) : physical k := ⟨1,physical_one⟩

namespace Reconstruction
variable (A : Reconstruction μ H) (L : Limit hb φ μ)

def action (L : Limit hb φ μ) : DenseTranslations A.state (Lattice 3) where
  dense := A.state_dense
  act := shift
  zero f := Subtype.ext (ContinuousMap.ext fun p => by simp [shift,shiftTest])
  add a b f := Subtype.ext (ContinuousMap.ext fun p => by
    simp [shift,shiftTest,add_assoc,add_comm b a])
  norm a f := by
    change ‖A.j (shiftTest a f.val)‖ = ‖A.j f.val‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [A.norm_sq,A.norm_sq]
    exact L.spatial a (fun w => f.val (past w) * f.val (future w)) (by fun_prop)

omit [NeZero k] in
theorem time_state (f : physical k) : A.transfer (A.state f) = A.state (delayOne f) :=
  Subtype.ext (A.time f.val)

def geometry : (A.step L).Translations 3 where
  U := (A.action L).V
  zero := (A.action L).op_zero
  add := (A.action L).op_add
  fixed a := (A.action L).V_apply a (unitTest k)
  comm a v := by
    change A.transfer ((A.action L).V a v) = (A.action L).V a (A.transfer v)
    refine A.state_dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro f
    rw [(A.action L).V_apply,A.time_state,A.time_state,(A.action L).V_apply]
    rfl

local notation "R" => A.step L
abbrev system := (A.geometry L).spatial
local notation "S" => A.system L
local notation "D" => SpatialOSData.toOSData (A.system L)

/-- Canonical real tests in the complex OS space. -/
def J : physical k →ₗ[ℝ] OSHilbert (S).B := (R).inclusion.toLinearMap.comp A.state

theorem total : Dense (Submodule.span ℂ (Set.range (A.J L)) : Set (OSHilbert (S).B)) :=
  (R).inclusion_total A.state A.state_dense

theorem matrix_element (f g : physical k) (n : ℕ) :
    ⟪A.J L f,osTransfer D n (A.J L g)⟫_ℂ = (reflected μ f.val g.val n : ℂ) :=
  ((R).matrix_element n (A.state f) (A.state g)).trans
    (congrArg Complex.ofReal (A.state_pair f g n))

theorem quotient (f g : physical k) :
    A.J L f = A.J L g ↔ reflected μ (f.val - g.val) (f.val - g.val) 0 = 0 := by
  change (R).embed (A.state f) = (R).embed (A.state g) ↔ _
  rw [(R).embed_injective.eq_iff,← A.null_iff,Subtype.ext_iff,A.state_val,A.state_val]

theorem vacuum : A.J L (unitTest k) = osVacuum D := (R).embed_vac

theorem translation (a : Lattice 3) (f : physical k) :
    (S).V a (A.J L f) = A.J L (shift a f) :=
  ((A.geometry L).spatial_embed a (A.state f)).trans
    (congrArg (R).embed ((A.action L).V_apply a f))

theorem later_test (f : physical k) :
    osTransfer D 1 (A.J L f) = A.J L (delayOne f) :=
  ((R).transfer_one (A.state f)).trans (congrArg (R).embed (A.time_state f))

theorem faithful (hk : 2 ≤ k) : Function.Injective (S).V := by
  intro a b h
  by_contra hn
  obtain ⟨f,hf,hm⟩ := A.moved L hk (a-b) (sub_ne_zero.mpr hn)
  have he (v) : (S).V (a-b) v = v := by
    rw [sub_eq_add_neg,(S).add,h,← (S).add,add_neg_cancel,(S).zero]
  have e := (A.translation L (a-b) ⟨f,hf⟩).symm.trans (he _)
  exact hm (congrArg Subtype.val ((R).embed_injective e))

theorem clustering : OSExpClustering D (Real.log 2) := by
  have he : -Real.log (1/2) = Real.log 2 := by rw [one_div,Real.log_inv,neg_neg]
  exact he ▸ (R).clustering

theorem unbounded (hk : 2 ≤ k) (C : ℝ) :
    ∃ v : osHamDomain D, C * ‖v.val‖^2 < (⟪v.val,osHam D v⟫_ℂ).re := by
  by_contra! h
  obtain ⟨v,hv⟩ := A.small_step L hk C
  have H := osTransfer_lower_of_energy_upper (R).data C h ((R).embed v)
  rw [(R).embed_norm,(R).transfer_one,(R).embed_inner,Complex.ofReal_re] at H
  exact hv.not_ge H

theorem massive (hk : 2 ≤ k) : SpatialMassGap (S) (Real.log 2) :=
  (S).massive (A.clustering L) (A.unbounded L hk)

end Reconstruction
end SpatialGraph.Thermo
end YangMills.OS
