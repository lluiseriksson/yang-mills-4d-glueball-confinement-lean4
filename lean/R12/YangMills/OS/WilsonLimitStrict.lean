import YangMills.OS.WilsonBoundaryEstimate
import YangMills.OS.WilsonLimitStates

/-!
# No zero modes on the Gauss-invariant OS space

First extend the uniform bound to completed vectors. Then take the
coefficient of the norm to zero. The test on the right need not be gauge
invariant, so the separating family is dense in the entire test space.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo.Reconstruction
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (A : Reconstruction μ H) (L : Limit hb φ μ)

include L in
theorem strict (v : A.space) (hv : v ≠ 0) : 0 < ⟪v,A.transfer v⟫ := by
  by_contra! hz
  have he : ⟪v,A.transfer v⟫ = 0 := le_antisymm hz (A.gap.positive.inner_nonneg_right v.val)
  have hprod (z : Test k) (h : z ∈ products k) : ⟪v.val,A.j z⟫ = 0 := by
    obtain ⟨u,hu,g,rfl⟩ := h
    have H (ε : ℝ) (hε : 0 < ε) :
        ⟪v.val,A.j (product u g)⟫^2 ≤ ε * ‖v‖^2 * ‖g‖^2 := by
      obtain ⟨C,hC⟩ := L.control u hu g hε
      have hh (w : A.space) : ⟪w.val,A.j (product u g)⟫^2 ≤
          (ε * ‖w‖^2 + C * ⟪w,A.transfer w⟫) * ‖g‖^2 := by
        refine A.state_dense.induction_on w (isClosed_le (by fun_prop) (by fun_prop)) ?_
        intro f
        have h₁ := A.state_pair f f 1
        rw [pow_one] at h₁
        rw [h₁,A.state_val,A.inner,show ‖A.state f‖^2 = _ from A.norm_sq f.val]
        exact hC f.val f.property
      simpa only [he,mul_zero,add_zero] using hh v
    have ht := ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul_const
      (‖v‖^2)).mul_const (‖g‖^2)
    have h := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => H ε hε)
    simp only [zero_mul] at h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  have hall (z : Test k) : ⟪v.val,A.j z⟫ = 0 := by
    refine closure_minimal (s := (Submodule.span ℝ (products k) : Set (Test k)))
      (t := {f | ⟪v.val,A.j f⟫ = 0}) ?_
      (isClosed_eq (continuous_const.inner A.continuous_j) continuous_const) (products_dense z)
    intro f hf
    change f ∈ Submodule.span ℝ (products k) at hf
    change ⟪v.val,A.j f⟫ = 0
    induction hf using Submodule.span_induction with
    | mem x hx => exact hprod x hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,inner_add_right,hx,hy,add_zero]
    | smul a x _ hx => rw [map_smul,real_inner_smul_right,hx,mul_zero]
  have h (x : H) : ⟪v.val,x⟫ = 0 :=
    A.dense.induction_on x (isClosed_eq (by fun_prop) continuous_const) hall
  exact hv (Subtype.ext (inner_self_eq_zero.mp (h v.val)))

omit [NeZero k] in
instance hasProjection : A.space.HasOrthogonalProjection := by
  letI : CompleteSpace A.space := A.complete
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

include L in
theorem support : A.spaceᗮ = A.T.ker := by
  have ht (x : H) (hx : x ∈ A.spaceᗮ) : A.T x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [A.gap.vacuum.symm]
    exact A.space.inner_left_of_mem_orthogonal (A.maps _) hx
  refine le_antisymm (fun x hx => ht x hx) ?_
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := A.space.exists_add_mem_mem_orthogonal x
  change A.T (y+z) = 0 at hx
  rw [map_add,ht z hz,add_zero] at hx
  by_cases h : y = 0
  · rwa [h,zero_add]
  have H := A.strict L ⟨y,hy⟩ (fun e => h (congrArg Subtype.val e))
  change 0 < ⟪y,A.T y⟫ at H
  rw [hx,inner_zero_right] at H
  exact (lt_irrefl _ H).elim

include L in
theorem closure_range : A.T.range.topologicalClosure = A.space := by
  have h := ContinuousLinearMap.orthogonal_ker A.T
  rw [A.gap.selfAdjoint,← A.support L, Submodule.orthogonal_orthogonal] at h
  exact h.symm

def step (L : Limit hb φ μ) : RealStep A.space (1/2) where
  T := A.transfer
  Ω := A.vac
  vac := A.vac_transfer
  strict := A.strict L
  bound := A.bound
  rate_pos := by norm_num
  rate_lt := by norm_num

end YangMills.OS.SpatialGraph.Thermo.Reconstruction
