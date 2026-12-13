import YangMills.OS.SlicePerron
import YangMills.OS.SliceGram

/-!
# Weighted Schur bound and the physical transfer

Work directly in the original L² norm. Subtract a multiple of the
rank-one kernel formed from the spatial dressing. The ground state
is a Schur weight for the remainder. A shift in the vacuum direction
then transfers the bound to the physical fluctuation space.
-/

noncomputable section
namespace YangMills.OS.Slice
open MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {K : Kernel X} {h : C(X, ℝ)}

theorem schur_sq (hp : ∀ p, 0 ≤ K p) (hh : ∀ x, 0 < h x)
    (f q : C(X, ℝ)) (hq : ∀ x, h x * q x = f x * f x) (x : X) :
    (step μ K f x)^2 ≤ step μ K h x * step μ K q x := by
  have hn : ∀ b : ℝ, 0 ≤ step μ K (q - (2*b) • f + b^2 • h) x := by
    intro b
    rw [step_apply]
    apply integral_nonneg
    intro y
    refine mul_nonneg (hp _) ?_
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    apply nonneg_of_mul_nonneg_right _ (hh y)
    nlinarith only [hq y, sq_nonneg (f y - b * h y)]
  simp only [map_add, map_sub, map_smul, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at hn
  have hd : discrim (step μ K h x) (-2 * step μ K f x) (step μ K q x) ≤ 0 := by
    apply discrim_le_zero
    intro b
    linarith only [hn b]
  unfold discrim at hd
  nlinarith

variable [SecondCountableTopology X]

theorem schur_norm (hs : Symm K) (hp : ∀ p, 0 ≤ K p)
    (hh : ∀ x, 0 < h x) {r : ℝ} (hr : 0 ≤ r) (he : ∀ x, step μ K h x ≤ r * h x)
    (f : C(X, ℝ)) : ‖inc μ (step μ K f)‖ ≤ r * ‖inc μ f‖ := by
  let q : C(X, ℝ) := ⟨fun x => f x * f x / h x,
    (f.continuous.mul f.continuous).div h.continuous (fun x => (hh x).ne')⟩
  have hq (x : X) : h x * q x = f x * f x := mul_div_cancel₀ _ (hh x).ne'
  have hq0 (x : X) : 0 ≤ q x := div_nonneg (mul_self_nonneg _) (hh x).le
  have step_q (x : X) : 0 ≤ step μ K q x := by
    rw [step_apply]
    exact integral_nonneg fun y => mul_nonneg (hp _) (hq0 y)
  have aux (x : X) : step μ K f x ^ 2 ≤ r * (h x * step μ K q x) := by
    rw [← mul_assoc]
    exact (schur_sq μ hp hh f q hq x).trans
      (mul_le_mul_of_nonneg_right (he x) (step_q x))
  have hi := integral_mono (μ := μ) (test_integrable (by fun_prop))
    (test_integrable (by fun_prop)) aux
  rw [integral_const_mul, ← inner_inc, ← step_symm μ hs, inner_inc] at hi
  have aux' (x : X) : step μ K h x * q x ≤ r * (f x * f x) := by
    rw [← hq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he x) (hq0 x)
  have hi' := integral_mono (μ := μ) (test_integrable (by fun_prop))
    (test_integrable (by fun_prop)) aux'
  rw [integral_const_mul] at hi'
  have bound := hi.trans (mul_le_mul_of_nonneg_left hi' hr)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_inc, inner_inc]
  simpa only [sq, mul_assoc] using bound

/-- A positive, L²-normalized eigenfunction in the physical test space.
The kernel K is the original unnormalized kernel. -/
structure Ground (M : Submodule ℝ C(X, ℝ)) (K : Kernel X) where
  ψ : M
  eigenvalue : ℝ
  pos : ∀ x, 0 < ψ.val x
  scale_pos : 0 < eigenvalue
  unit : ‖inc μ ψ.val‖ = 1
  eigen : step μ K ψ.val = eigenvalue • ψ.val
  symm : Symm K
  nonneg : ∀ p, 0 ≤ K p
  stable : ∀ f ∈ M, step μ K f ∈ M

namespace Ground
variable {μ} {M : Submodule ℝ C(X, ℝ)} (G : Ground μ M K)

def normalized := G.eigenvalue⁻¹ • K

omit [SecondCountableTopology X] in
theorem normalized_step (f : C(X, ℝ)) :
    step μ G.normalized f = G.eigenvalue⁻¹ • step μ K f := by
  ext x
  simp [step_apply, normalized, mul_assoc, integral_const_mul]

omit [SecondCountableTopology X] in
theorem fixed : step μ G.normalized G.ψ.val = (1 : ℝ) • G.ψ.val := by
  rw [G.normalized_step, G.eigen, inv_smul_smul₀ G.scale_pos.ne', one_smul]

omit [SecondCountableTopology X] in
theorem symmetric : Symm G.normalized :=
  fun x y => by simp [normalized, G.symm x y]

omit [SecondCountableTopology X] in
theorem positive_entries (p : X × X) : 0 ≤ G.normalized p :=
  mul_nonneg (inv_nonneg.mpr G.scale_pos.le) (G.nonneg p)

def act : M →ₗ[ℝ] M :=
  ((step μ G.normalized).comp M.subtype).codRestrict M fun f => by
    change step μ G.normalized f.val ∈ M
    rw [G.normalized_step]
    exact M.smul_mem _ (G.stable _ f.property)

def transfer : Space μ M →L[ℝ] Space μ M :=
  ((state μ M).comp G.act).extendOfNorm (state μ M)

def vacuum := state μ M G.ψ

theorem transfer_state (f : M) :
    G.transfer (state μ M f) = state μ M (G.act f) := by
  apply LinearMap.extendOfNorm_eq (f := (state μ M).comp G.act) (state_dense μ M)
  exact ⟨1, fun g => schur_norm μ G.symmetric G.positive_entries G.pos zero_le_one
    (fun x => by rw [G.fixed]; exact le_rfl) g.val⟩

theorem matrix_element (f g : M) :
    ⟪state μ M f,G.transfer (state μ M g)⟫ =
      G.eigenvalue⁻¹ * pair μ f.val g.val K := by
  rw [G.transfer_state, pair_step, ← real_inner_smul_right, ← map_smul, ← G.normalized_step]
  rfl

theorem vacuum_transfer : VacuumTransfer G.transfer G.vacuum := by
  constructor
  · intro v w
    refine (state_dense μ M).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ v w
    intro f g
    erw [G.transfer_state f, G.transfer_state g]
    exact step_symm μ G.symmetric f.val g.val
  · exact G.unit
  · unfold vacuum
    erw [G.transfer_state G.ψ]
    exact congrArg (state μ M) (Subtype.ext (G.fixed.trans (one_smul _ _)))

/-- If a rank-one subtraction contracts, the same bound holds on the
orthogonal complement of the fixed unit vector. Shift a fluctuation by a
multiple of Ω so that the rank-one term vanishes. -/
theorem rank_one_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω d : H} (ht : VacuumTransfer T Ω) {δ r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 1) (hd : ⟪d,Ω⟫ ≠ 0)
    (hb : ∀ v, ‖T v - δ • (⟪d,v⟫ • d)‖ ≤ r * ‖v‖) :
    ‖projectedTransfer T Ω‖ ≤ r := by
  have aux (v : H) (hv : ⟪Ω,v⟫ = 0) : ‖T v‖ ≤ r * ‖v‖ := by
    let c := ⟪d,v⟫ / ⟪d,Ω⟫
    have hc : ⟪d,v - c • Ω⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hd, sub_self]
    have h := hb (v - c • Ω)
    rw [hc, zero_smul, smul_zero, sub_zero, map_sub, map_smul, ht.fix] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have norm (w : H) (hw : ⟪Ω,w⟫ = 0) : ‖w - c • Ω‖^2 = ‖w‖^2 + c^2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, ht.inner_vacuum_self,
        real_inner_self_eq_norm_sq, real_inner_comm Ω w, hw]
      ring
    rw [norm _ (by rw [← ht.symm, ht.fix, hv]), mul_pow, norm v hv] at hsq
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    nlinarith only [hsq, mul_le_of_le_one_left (sq_nonneg c) (pow_le_one₀ hr hu (n := 2))]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro v
  have h := aux (v - ⟪Ω,v⟫ • Ω) (by
    rw [inner_sub_right, real_inner_smul_right, ht.inner_vacuum_self, mul_one, sub_self])
  rw [map_sub, map_smul, ht.fix] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hr)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, ht.inner_vacuum_self,
    real_inner_self_eq_norm_sq, real_inner_comm v Ω]
  nlinarith [sq_nonneg ⟪Ω,v⟫]

/-- Only the bounds on the kinetic factor L enter the final estimate. -/
theorem gap [μ.IsOpenPosMeasure] {L : Kernel X} {a b : ℝ} (B : Bounds L a b)
    (D : M) (hd : ∀ x, 0 < D.val x) (hk : K = L * rankOne D.val) :
    ‖projectedTransfer G.transfer G.vacuum‖ ≤ 1 - a/b := by
  let δ := G.eigenvalue⁻¹ * a
  let R := G.normalized - δ • rankOne D.val
  have ha := B.pos
  have hb := ha.trans_le B.le
  have hu : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one hb).mpr B.le)
  have hl : 1-a/b ≤ 1 := sub_le_self _ (by positivity)
  have hs : Symm R := by
    intro x y
    simp [R, rankOne, G.symmetric x y, mul_comm (D.val x)]
  have est (p : X × X) : 0 ≤ R p ∧ R p ≤ (1-a/b) * G.normalized p := by
    have hp : 0 ≤ G.eigenvalue⁻¹ * rankOne D.val p :=
      mul_nonneg (inv_nonneg.mpr G.scale_pos.le) (mul_nonneg (hd _).le (hd _).le)
    have he : G.normalized p = G.eigenvalue⁻¹ * rankOne D.val p * L p := by
      change G.eigenvalue⁻¹ * K p = _
      rw [congrArg (fun F : Kernel X => F p) hk, ContinuousMap.mul_apply]
      ring
    have hle : a/b * L p ≤ a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      exact mul_le_mul_of_nonneg_left (B.range _).2 ha.le
    simp only [R, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, he, δ]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left (B.range p).1 hp,
      mul_le_mul_of_nonneg_left hle hp]
  have hr (x : X) : step μ R G.ψ.val x ≤ (1-a/b) * G.ψ.val x := by
    have h (y : X) : R (x,y) * G.ψ.val y ≤ (1-a/b) * (G.normalized (x,y) * G.ψ.val y) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (est _).2 (G.pos _).le
    have hi := integral_mono (μ := μ) (test_integrable (by fun_prop))
      (test_integrable (by fun_prop)) h
    rw [integral_const_mul, ← step_apply μ G.normalized, G.fixed, one_smul] at hi
    rw [step_apply]
    exact hi
  have heq (f : C(X, ℝ)) : step μ R f = step μ G.normalized f -
      δ • (⟪inc μ D.val,inc μ f⟫ • D.val) := by
    ext x
    simp only [step_apply, R, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul, sub_mul, mul_assoc, rankOne, ContinuousMap.coe_mk]
    rw [integral_sub (test_integrable (by fun_prop)) (test_integrable (by fun_prop)),
      integral_const_mul, integral_const_mul, inner_inc, mul_comm (D.val x)]
  have hn : ⟪state μ M D,G.vacuum⟫ ≠ 0 := by
    rw [vacuum, state_inner]
    exact (mean_pos μ (D.val * G.ψ.val) (fun x => mul_pos (hd x) (G.pos x))).ne'
  apply rank_one_bound G.vacuum_transfer (δ := δ) hu hl hn
  intro v
  refine (state_dense μ M).induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro f
  erw [G.transfer_state f]
  have bound := schur_norm μ hs (fun p => (est p).1) G.pos hu hr f.val
  rw [heq, map_sub, map_smul, map_smul] at bound
  exact bound

end Ground
end YangMills.OS.Slice
