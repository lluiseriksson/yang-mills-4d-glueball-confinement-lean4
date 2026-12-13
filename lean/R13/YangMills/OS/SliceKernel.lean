import YangMills.OS.WilsonAverages
import YangMills.OS.TransferGap

/-!
# Real transfer on a compact probability slice

The physical space is the closure in Haar L² of continuous invariant tests.
A symmetric stochastic kernel bounded below by ε gives a projected norm
bound of 1 - ε. Positivity as a Hilbert operator is a separate input, tested
only on the continuous functions. The extension preserves the actual integral.
-/

noncomputable section
namespace YangMills.OS.Slice
open MeasureTheory Topology
open scoped RealInnerProductSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

abbrev Kernel (X : Type) [TopologicalSpace X] := C(X × X, ℝ)

def step (K : Kernel X) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨fun x => ⟪inc μ (K.curry x), inc μ f⟫,
    (inc μ |>.continuous.comp K.curry.continuous).inner continuous_const⟩
  map_add' f g := by ext x; simp [inner_add_right]
  map_smul' c f := by ext x; simp [real_inner_smul_right]

theorem step_apply (K : Kernel X) (f : C(X, ℝ)) (x : X) :
    step μ K f x = ∫ y, K (x,y) * f y ∂μ :=
  inner_inc μ (K.curry x) f

def Symm (K : Kernel X) : Prop := ∀ x y, K (x,y) = K (y,x)

variable [SecondCountableTopology X]

/-- Pairing as a continuous functional of the continuous kernel. -/
def pair (f g : C(X, ℝ)) : Kernel X →L[ℝ] ℝ :=
  (innerSL ℝ (inc (μ.prod μ)
    (⟨fun p => f p.1 * g p.2, by fun_prop⟩ : Kernel X))).comp (inc (μ.prod μ))

theorem pair_apply (f g : C(X, ℝ)) (K : Kernel X) :
    pair μ f g K = ∫ p, f p.1 * g p.2 * K p ∂(μ.prod μ) :=
  inner_inc (μ.prod μ) _ K

theorem pair_step (f g : C(X, ℝ)) (K : Kernel X) :
    pair μ f g K = ⟪inc μ f, inc μ (step μ K g)⟫ := by
  rw [inner_inc, pair_apply, integral_prod _ (test_integrable (by fun_prop))]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [step_apply, ← integral_const_mul]
  simp only [mul_assoc, mul_comm (g _) (K _)]

theorem pair_one (f g : C(X, ℝ)) :
    pair μ f g 1 = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  simp only [pair_apply, ContinuousMap.one_apply, mul_one]
  exact integral_prod_mul _ _

theorem step_symm {K : Kernel X} (hs : Symm K) (f g : C(X, ℝ)) :
    ⟪inc μ (step μ K f), inc μ g⟫ = ⟪inc μ f, inc μ (step μ K g)⟫ := by
  rw [real_inner_comm, ← pair_step, ← pair_step, pair_apply, pair_apply,
    integral_prod _ (test_integrable (by fun_prop)),
    integral_prod _ (test_integrable (by fun_prop))]
  rw [integral_integral_swap (by apply test_integrable; unfold Function.uncurry; fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with y
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hs, mul_comm (g x)]

omit [SecondCountableTopology X] in
theorem step_const (K : Kernel X) (r : ℝ) (hr : ∀ x, (∫ y, K (x,y) ∂μ) = r) :
    step μ K 1 = r • (1 : C(X, ℝ)) := by
  ext x
  simp [step_apply, hr]


omit [SecondCountableTopology X] in
theorem step_sq {K : Kernel X} (hp : ∀ p, 0 ≤ K p)
    {r : ℝ} (hr : ∀ x, (∫ y, K (x,y) ∂μ) = r) (f : C(X, ℝ)) (x : X) :
    (step μ K f x)^2 ≤ r * step μ K (f*f) x := by
  let a := step μ K f x
  have hn : ∀ b : ℝ, 0 ≤ step μ K (f*f - (2*b) • f + b^2 • 1) x := by
    intro b
    rw [step_apply]
    apply integral_nonneg
    intro y
    refine mul_nonneg (hp _) ?_
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, ContinuousMap.one_apply, smul_eq_mul]
    nlinarith [sq_nonneg (f y - b)]
  simp only [map_add, map_sub, map_smul, step_const μ K r hr, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one] at hn
  have hd : discrim r (-2 * a) (step μ K (f*f) x) ≤ 0 := by
    apply discrim_le_zero
    intro b
    specialize hn b
    change 0 ≤ _ - _ * a + _ at hn
    linarith
  unfold discrim at hd
  change a^2 ≤ _
  nlinarith

theorem step_norm {K : Kernel X} (hs : Symm K) (hp : ∀ p, 0 ≤ K p)
    {r : ℝ} (hr : ∀ x, (∫ y, K (x,y) ∂μ) = r) (f : C(X, ℝ)) :
    ‖inc μ (step μ K f)‖ ≤ r * ‖inc μ f‖ := by
  have he := step_symm μ hs 1 (f*f)
  rw [step_const μ K r hr, map_smul, real_inner_smul_left, inner_inc, inner_inc] at he
  simp only [ContinuousMap.one_apply, one_mul, ContinuousMap.mul_apply] at he
  have h := integral_mono (μ := μ) (test_integrable (by fun_prop))
    (test_integrable (by fun_prop)) (step_sq μ hp hr f)
  rw [integral_const_mul, ← he] at h
  have hn : 0 ≤ r := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    rw [← hr x]
    exact integral_nonneg fun y => hp _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_inc, inner_inc]
  simpa only [sq, mul_assoc] using h

section Physical
variable (M : Submodule ℝ C(X, ℝ))

abbrev embed := (inc μ).toLinearMap.comp M.subtype

/-- All continuous physical tests completed in the original slice L² norm. -/
abbrev Space := (LinearMap.range (embed μ M)).topologicalClosure

instance spaceComplete : @CompleteSpace (Space μ M)
    (inferInstanceAs (NormedAddCommGroup (Space μ M))).toUniformSpace :=
  (LinearMap.range (embed μ M)).isClosed_topologicalClosure.completeSpace_coe

def state : M →ₗ[ℝ] Space μ M :=
  (embed μ M).codRestrict _ fun f =>
    (LinearMap.range (embed μ M)).le_topologicalClosure (LinearMap.mem_range_self _ f)

omit [SecondCountableTopology X] in
theorem state_dense : DenseRange (state μ M) := by
  intro v
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change v.val ∈ closure (Subtype.val '' Set.range (state μ M))
  rw [← Set.range_comp]
  exact v.property

omit [SecondCountableTopology X] in
theorem state_inner (f g : M) :
    ⟪state μ M f, state μ M g⟫ = ∫ x, f.val x * g.val x ∂μ :=
  inner_inc μ _ _

/-- A symmetric Markov kernel preserving the physical test space. -/
structure Law (K : Kernel X) : Prop where
  symm : Symm K
  nonneg : ∀ p, 0 ≤ K p
  row : ∀ x, (∫ y, K (x,y) ∂μ) = 1
  stable : ∀ f : M, step μ K f.val ∈ M

variable {μ M} {K : Kernel X} (L : Law μ M K)

def Law.act : M →ₗ[ℝ] M :=
  ((step μ K).comp M.subtype).codRestrict M L.stable

def Law.transfer : Space μ M →L[ℝ] Space μ M :=
  ((state μ M).comp L.act).extendOfNorm (state μ M)

theorem Law.transfer_state (f : M) :
    L.transfer (state μ M f) = state μ M (L.act f) := by
  apply LinearMap.extendOfNorm_eq (f := (state μ M).comp L.act) (state_dense μ M)
  exact ⟨1, fun g => step_norm μ L.symm L.nonneg L.row g.val⟩

theorem Law.matrix_element (f g : M) :
    ⟪state μ M f, L.transfer (state μ M g)⟫ = pair μ f.val g.val K := by
  rw [L.transfer_state, pair_step]
  rfl

theorem Law.vacuum (h : (1 : C(X, ℝ)) ∈ M) :
    VacuumTransfer L.transfer (state μ M ⟨1,h⟩) := by
  constructor
  · intro v w
    refine (state_dense μ M).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ v w
    intro f g
    erw [L.transfer_state f, L.transfer_state g]
    exact step_symm μ L.symm f.val g.val
  · have he := state_inner μ M ⟨1,h⟩ ⟨1,h⟩
    rw [real_inner_self_eq_norm_sq] at he
    simp only [ContinuousMap.one_apply, mul_one, integral_const, probReal_univ, one_smul] at he
    nlinarith [norm_nonneg (state μ M ⟨1,h⟩)]
  · erw [L.transfer_state ⟨1,h⟩]
    congr 1
    apply Subtype.ext
    exact (step_const μ K 1 L.row).trans (one_smul _ _)

theorem Law.positive (h : (1 : C(X, ℝ)) ∈ M)
    (hq : ∀ f : M, 0 ≤ pair μ f.val f.val K) : L.transfer.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(L.vacuum h).symm, fun v => ?_⟩
  rw [real_inner_comm]
  refine (state_dense μ M).induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro f
  erw [L.matrix_element f f]
  exact hq f

theorem projected_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (hv : VacuumTransfer T Ω) {ε : ℝ} (he : ε ≤ 1)
    (hb : ∀ v, ‖T v - ε • (⟪Ω,v⟫ • Ω)‖ ≤ (1-ε) * ‖v‖) :
    ‖projectedTransfer T Ω‖ ≤ 1 - ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr he)
  intro v
  have ho : ⟪Ω,v - ⟪Ω,v⟫ • Ω⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hv.inner_vacuum_self, mul_one, sub_self]
  have ht := hb (v - ⟪Ω,v⟫ • Ω)
  rw [ho, zero_smul, smul_zero, sub_zero, map_sub, map_smul, hv.fix] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr he))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hv.inner_vacuum_self,
    real_inner_self_eq_norm_sq, real_inner_comm v Ω]
  nlinarith [sq_nonneg ⟪Ω,v⟫]

/-- Remove the constant kernel before applying the L² estimate. -/
theorem Law.gap (h : (1 : C(X, ℝ)) ∈ M) {ε : ℝ} (he : ε ≤ 1) (hl : ∀ p, ε ≤ K p) :
    ‖projectedTransfer L.transfer (state μ M ⟨1,h⟩)‖ ≤ 1 - ε := by
  let Ω := state μ M ⟨1,h⟩
  let R := K - ε • (1 : Kernel X)
  have hs : Symm R := fun x y => by simp [R, L.symm x y]
  have hp : ∀ p, 0 ≤ R p := fun p => by simpa [R] using hl p
  have hr : ∀ x, (∫ y, R (x,y) ∂μ) = 1 - ε := by
    intro x
    simp only [R, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    rw [integral_sub (test_integrable (by fun_prop)) (integrable_const _), L.row]
    simp
  have hb : ∀ v, ‖L.transfer v - ε • (⟪Ω,v⟫ • Ω)‖ ≤ (1-ε) * ‖v‖ := by
    intro v
    refine (state_dense μ M).induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro f
    rw [L.transfer_state]
    have eq : step μ R f.val = step μ K f.val - ε • ((∫ y, f.val y ∂μ) • 1) := by
      ext x
      simp only [step_apply, R, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one, sub_mul]
      rw [integral_sub (test_integrable (by fun_prop)) (test_integrable (by fun_prop)),
        integral_const_mul]
    have hb := step_norm μ hs hp hr f.val
    rw [eq, map_sub, map_smul, map_smul] at hb
    have hm : ⟪Ω,state μ M f⟫ = ∫ y, f.val y ∂μ := by
      rw [state_inner]
      simp
    rw [hm]
    exact hb
  have hv := L.vacuum h
  exact projected_bound hv he hb

end Physical
end YangMills.OS.Slice
