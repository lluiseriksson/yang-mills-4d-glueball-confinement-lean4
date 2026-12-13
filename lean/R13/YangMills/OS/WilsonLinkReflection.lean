import YangMills.OS.WilsonInfiniteEvolution

/-!
# The same completion from link reflection on unrestricted tests

All tests can be used if the cut is placed between two slices. The
half-time translation after orthogonal projection realizes precisely
this second semidefinite form. It has dense complex span in the same
space as the time-zero gauge-invariant tests.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo.Reconstruction
open MeasureTheory TwoSided
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (A : Reconstruction μ H) (L : Limit hb φ μ)

local notation "R" => A.step L
local notation "S" => A.system L
local notation "D" => SpatialOSData.toOSData (A.system L)

def project : Test k →ₗ[ℝ] A.space := A.space.orthogonalProjection.toLinearMap.comp A.j

omit [NeZero k] in
theorem project_state (f : physical k) : A.project f.val = A.state f :=
  A.space.orthogonalProjection_mem_subspace_eq_self (A.state f)

include L in
theorem project_step (f : Test k) :
    A.transfer (A.project f) = A.state ⟨later f,physical_later f⟩ := by
  have h := A.space.sub_starProjection_mem_orthogonal (A.j f)
  rw [A.support L] at h
  change A.T (A.j f - (A.project f).val) = 0 at h
  rw [map_sub,A.time,sub_eq_zero] at h
  exact Subtype.ext h.symm

def link : Test k →ₗ[ℝ] OSHilbert (S).B := by
  haveI := osHilbert_isScalarTower (S).B
  exact ((osTransfer D (1/2)).restrictScalars ℝ).toLinearMap.comp
    ((R).inclusion.toLinearMap.comp A.project)

theorem link_apply (f : Test k) :
    A.link L f = osTransfer D (1/2) ((R).embed (A.project f)) := rfl

theorem link_vac : A.link L 1 = osVacuum D := by
  rw [A.link_apply,show A.project 1 = A.vac from A.project_state (unitTest k)]
  exact (congrArg (osTransfer D (1/2)) (R).embed_vac).trans (osTransfer_vac D _)

theorem link_pair (f g : Test k) (n : ℕ) :
    ⟪A.link L f,osTransfer D n (A.link L g)⟫_ℂ = (reflected μ f g (n+1) : ℂ) := by
  have ht : (1/2 : NNReal) + (n + 1/2) = ↑(n+1 : ℕ) := by
    rw [add_left_comm,add_halves,Nat.cast_succ]
  rw [A.link_apply,A.link_apply,osTransfer_inner_symm,← osTransfer_add_apply,
    ← osTransfer_add_apply,add_assoc,ht]
  refine ((R).matrix_element (n+1) (A.project f) (A.project g)).trans ?_
  apply congrArg Complex.ofReal
  change ⟪A.project f,(A.transfer ^ (n+1)) (A.project g)⟫_ℝ = _
  rw [pow_succ,ContinuousLinearMap.mul_apply,A.project_step L]
  rw [show A.project f = A.space.orthogonalProjection (A.j f) from rfl,
    Submodule.inner_orthogonalProjection_eq_of_mem_right,A.transfer_pow,A.state_val,
    ← A.time,← ContinuousLinearMap.mul_apply,← pow_succ,A.pair]

theorem link_null (f g : Test k) :
    A.link L f = A.link L g ↔ reflected μ (f-g) (f-g) 1 = 0 := by
  have h := A.link_pair L (f-g) (f-g) 0
  rw [Nat.cast_zero,osTransfer_zero,ContinuousLinearMap.one_apply,map_sub] at h
  rw [← sub_eq_zero,← inner_self_eq_zero (𝕜 := ℂ),h,Complex.ofReal_eq_zero]

theorem link_later (f : Test k) : osTransfer D 1 (A.link L f) = A.link L (later f) := by
  rw [A.link_apply,A.link_apply,← osTransfer_add_apply,add_comm,osTransfer_add_apply]
  have h : osTransfer D 1 ((R).embed (A.project f)) = (R).embed (A.project (later f)) :=
    ((R).transfer_one _).trans (congrArg (R).embed
      ((A.project_step L f).trans (A.project_state ⟨_,physical_later f⟩).symm))
  rw [h]

theorem link_shift (a : Lattice 3) (f : Test k) :
    (S).V a (A.link L f) = A.link L (shiftTest a f) := by
  apply osTransfer_injective D 1
  rw [(S).transfer,A.link_later,A.link_later]
  have h (g : physical k) : A.link L g.val = osTransfer D (1/2) (A.J L g) := by
    rw [A.link_apply,A.project_state]
    rfl
  rw [h ⟨_,physical_later f⟩,← (S).transfer,A.translation,h ⟨_,physical_later (shiftTest a f)⟩]
  rfl

theorem link_total : Dense (Submodule.span ℂ (Set.range (A.link L)) : Set (OSHilbert (S).B)) := by
  let K := Submodule.span ℂ (Set.range (A.link L))
  let T := osTransfer D (1/2)
  have he : Submodule.span ℂ (Set.range (A.J L)) ≤ K.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    apply Submodule.subset_span
    exact ⟨f.val,by rw [A.link_apply,A.project_state]; rfl⟩
  intro v
  refine (osTransfer_denseRange D (1/2)).induction_on v (K.isClosed_topologicalClosure) ?_
  intro w
  exact (K.isClosed_topologicalClosure.preimage T.continuous).closure_subset_iff.mpr
    (fun z hz => K.le_topologicalClosure (he hz)) (A.total L w)

end YangMills.OS.SpatialGraph.Thermo.Reconstruction
