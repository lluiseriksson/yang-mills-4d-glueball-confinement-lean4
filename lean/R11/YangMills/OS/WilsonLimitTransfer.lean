import YangMills.OS.WilsonReflectionLaw

/-!
# Discrete OS reconstruction for a limiting path law

The completion of a seminormed space automatically separates its null
vectors. No lower bound on the positive transfer is needed. In particular
the limit is allowed to have a zero mode.
-/

noncomputable section
namespace YangMills.OS.TwoSided
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 4096

theorem realize {E : Type} [AddCommGroup E] [Module ℝ E]
    (p : PreInnerProductSpace.Core ℝ E) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (j : E →ₗ[ℝ] H), DenseRange j ∧ ∀ x y, ⟪j x,j y⟫ = p.inner x y := by
  letI : SeminormedAddCommGroup E := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ E _ _ _ p
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore p
  exact ⟨UniformSpace.Completion E,inferInstance,inferInstance,inferInstance,
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)).toLinearMap,
    UniformSpace.Completion.denseRange_coe,fun x y => UniformSpace.Completion.inner_coe x y⟩

theorem next_past {X A : Type} [Group A] (w : World X A) : next (past (move 1 w)) = past w := by
  have he (i : ℕ) : -((↑(i+1 : ℕ) : ℤ)+1)+1 = -((i : ℤ)+1) := by omega
  simp only [next,past,move,he]
  norm_num

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
  [MeasurableSpace X] [MeasurableSpace A] [BorelSpace X] [BorelSpace A]
  [SecondCountableTopology X] [SecondCountableTopology A]
  [Group A] [ContinuousInv A] [CompactSpace X] [CompactSpace A]
  {μ : ProbabilityMeasure (World X A)}

def later : C(Half X A,ℝ) →ₗ[ℝ] C(Half X A,ℝ) where
  toFun f := ⟨fun u => f (next u), by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [BorelSpace X] [BorelSpace A] [SecondCountableTopology X] [SecondCountableTopology A]
  [CompactSpace X] [CompactSpace A] in
theorem Massive.slide (h : Massive μ) (f g : C(Half X A, ℝ)) (n : ℕ) :
    reflected μ (later f) g n = reflected μ f g (n+1) := by
  have ht := h.time (fun w => f (next (past w)) * g (delay n (future w))) (by fun_prop)
  simp_rw [next_past,future_move] at ht
  exact ht.symm

@[implicit_reducible]
def Massive.form (h : Massive μ) : PreInnerProductSpace.Core ℝ C(Half X A, ℝ) where
  inner f g := reflected μ f g 0
  conj_inner_symm x y := h.symm y x
  re_inner_nonneg f := h.positive f 0
  add_left f g q := by
    simp only [reflected,expect,ContinuousMap.add_apply,add_mul]
    rw [integral_add (Slice.test_integrable (by fun_prop)) (Slice.test_integrable (by fun_prop))]
  smul_left f g r := by
    simp only [reflected,expect,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
    rfl

/-- A dense set of vectors labelled by the original half-space tests, with
one time step induced by the forward shift. -/
def HasTransfer (μ : ProbabilityMeasure (World X A)) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (j : C(Half X A,ℝ) →ₗ[ℝ] H) (T : H →L[ℝ] H),
    DenseRange j ∧ TransferGap T (j 1) (1/2) ∧ (∀ f, T (j f) = j (later f)) ∧
    (∀ f g n, ⟪j f,(T ^ n) (j g)⟫ = reflected μ f g n) ∧
    ∀ f, ⟪j 1,j f⟫ = mean μ f

theorem Massive.reconstruct (h : Massive μ) : HasTransfer μ := by
  obtain ⟨H,ng,ip,cs,j,hd,hj⟩ := realize h.form
  change ∀ f g, ⟪j f,j g⟫ = reflected μ f g 0 at hj
  have hm (f) : ⟪j 1,j f⟫ = mean μ f := by
    rw [hj]
    simp [reflected,mean,delay]
  have hs (f g) : ⟪j (later f),j g⟫ = ⟪j f,j (later g)⟫ := by
    rw [hj,hj,h.slide]
    rfl
  have hsq (f) : ‖j (later f)‖^2 = reflected μ f f 2 := by
    rw [← real_inner_self_eq_norm_sq,hj,h.slide]
    rfl
  have hb (f) : ‖j (later f)‖ ≤ ‖j f‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsq,← real_inner_self_eq_norm_sq,hj]
    have h₀ := (h.bounds f 0).1
    have h₂ := (h.bounds f 2).2
    unfold connected at h₀ h₂
    linarith
  let T := (j.comp later).extendOfNorm j
  have ht (f) : T (j f) = j (later f) :=
    LinearMap.extendOfNorm_eq (f := j.comp later) hd
      ⟨1,fun g => (hb g).trans (one_mul _).symm.le⟩ f
  have hv : VacuumTransfer T (j 1) := by
    constructor
    · intro v w
      refine hd.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ v w
      intro f g
      rw [ht,ht,hs]
    · have he : ‖j 1‖^2 = 1 := by
        rw [← real_inner_self_eq_norm_sq,hm]
        simp [mean,expect]
      nlinarith [norm_nonneg (j 1)]
    · exact ht 1
  have hp : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨hv.symm,fun v => ?_⟩
    refine hd.induction_on v (isClosed_le continuous_const (by fun_prop)) ?_
    intro f
    rw [ht,hj,h.slide]
    exact h.positive f 1
  have hg : ‖projectedTransfer T (j 1)‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    refine hd.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro f
    apply le_of_sq_le_sq _ (by positivity)
    rw [projectedTransfer_apply,← real_inner_self_eq_norm_sq,inner_sub_sub_self,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right,hv.inner_vacuum_self,real_inner_comm (j 1) (T (j f)),
      ← hv.symm (j 1) (j f),hv.fix,hm,
      real_inner_self_eq_norm_sq,ht,hsq,mul_pow,← real_inner_self_eq_norm_sq,hj]
    have hh := (h.bounds f 2).2
    unfold connected at hh
    nlinarith only [hh,sq_nonneg (mean μ f)]
  refine ⟨H,ng,ip,cs,j,T,hd,hv.gap hp hg (by norm_num),ht,?_,hm⟩
  intro f g n
  induction n generalizing f with
  | zero => rw [pow_zero,ContinuousLinearMap.one_apply,hj]
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,← hv.symm,ht,ih,h.slide]

end YangMills.OS.TwoSided
