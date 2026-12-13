import YangMills.OS.WilsonHalfSpace

/-!
# Reflection-positive path laws with a uniform gap

The closed conditions involve only integrals of continuous functions.
A single weak limit therefore works for every test and every separation.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory Filter Topology TwoSided
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096

namespace TwoSided

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
  [MeasurableSpace X] [MeasurableSpace A] [BorelSpace X] [BorelSpace A]
  [SecondCountableTopology X] [SecondCountableTopology A]
  [Group A] [ContinuousInv A]

def mean (μ : ProbabilityMeasure (World X A)) (f : C(Half X A, ℝ)) :=
  expect μ (fun w => f (future w))

def reflected (μ : ProbabilityMeasure (World X A)) (f g : C(Half X A, ℝ)) (n : ℕ) :=
  expect μ (fun w => f (past w) * g (delay n (future w)))

def connected (μ : ProbabilityMeasure (World X A)) (f : C(Half X A, ℝ)) (n : ℕ) :=
  reflected μ f f n - mean μ f ^ 2

structure Massive (μ : ProbabilityMeasure (World X A)) : Prop where
  time : ∀ F : World X A → ℝ, Continuous F → expect μ (fun w => F (move 1 w)) = expect μ F
  symm : ∀ f g, reflected μ f g 0 = reflected μ g f 0
  bounds : ∀ f n, 0 ≤ connected μ f n ∧ connected μ f n ≤ connected μ f 0 * (1/2)^n

variable {μ : ProbabilityMeasure (World X A)}

omit [BorelSpace X] [BorelSpace A] [SecondCountableTopology X] [SecondCountableTopology A] [ContinuousInv A] in
theorem Massive.positive (h : Massive μ) (f : C(Half X A, ℝ)) (n : ℕ) :
    0 ≤ reflected μ f f n :=
  (sq_nonneg _).trans (sub_nonneg.mp (h.bounds f n).1)

omit [BorelSpace X] [BorelSpace A] [SecondCountableTopology X] [SecondCountableTopology A] [ContinuousInv A] in
theorem Massive.decay (h : Massive μ) (f : C(Half X A, ℝ)) (n : ℕ) :
    |connected μ f n| ≤ connected μ f 0 * Real.exp (-(Real.log 2) * n) := by
  rw [abs_of_nonneg (h.bounds f n).1,mul_comm (-(Real.log 2)),Real.exp_nat_mul,
    Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2),← one_div]
  exact (h.bounds f n).2

variable [CompactSpace X] [CompactSpace A] {ν : ℕ → ProbabilityMeasure (World X A)}

theorem massive_limit (h : Tendsto ν atTop (𝓝 μ)) (hv : ∀ m, Massive (ν m)) : Massive μ := by
  have hp (f g : C(Half X A, ℝ)) (n : ℕ) :
      Tendsto (fun m => reflected (ν m) f g n) atTop (𝓝 (reflected μ f g n)) :=
    weak_expect h (F := fun w => f (past w) * g (delay n (future w))) (by fun_prop)
  have hc (f : C(Half X A, ℝ)) (n : ℕ) :
      Tendsto (fun m => connected (ν m) f n) atTop (𝓝 (connected μ f n)) :=
    (hp f f n).sub ((weak_expect h (F := fun w => f (future w)) (by fun_prop)).pow 2)
  constructor
  · intro F hf
    exact tendsto_nhds_unique (weak_expect h (F := fun w => F (move 1 w)) (by fun_prop))
      ((weak_expect h hf).congr' (Eventually.of_forall fun m => ((hv m).time F hf).symm))
  · intro f g
    exact tendsto_nhds_unique (hp f g 0)
      ((hp g f 0).congr' (Eventually.of_forall fun m => (hv m).symm g f))
  · intro f n
    exact ⟨ge_of_tendsto (hc f n) (Eventually.of_forall fun m => ((hv m).bounds f n).1),
      le_of_tendsto_of_tendsto (hc f n) ((hc f 0).mul_const _)
        (Eventually.of_forall fun m => ((hv m).bounds f n).2)⟩

end TwoSided

namespace SpatialGraph
variable {G : SpatialGraph} {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (G.Paths k)}

theorem Stationary.massive (hb : 0 < β) (h : G.Stationary hb.le μ)
    (hg : ‖projectedTransfer (G.transfer k hb.le) (G.vacuum k hb.le)‖ ≤ 1/2) :
    Massive μ := by
  let T := G.transfer k hb.le
  let Ω := G.vacuum k hb.le
  let v (m : ℕ) := G.rayVector (k := k) hb.le m
  have h0 (f g : C(G.Rays k,ℝ)) :
      Tendsto (fun m => ∫ x, G.amp hb.le m f x * G.amp hb.le m g x ∂G.μ k) atTop
        (𝓝 (reflected μ f g 0)) := by
    have H := h.windows 0 0 (F := fun w => f (past w) * g (future w)) (by fun_prop)
    simp_rw [Nat.add_zero,G.amp_pair] at H
    exact H
  have hv (f : C(G.Rays k,ℝ)) :
      Tendsto (fun m => ⟪Ω,v m f⟫) atTop (𝓝 (mean μ f)) := by
    have H := h.windows 0 0 (F := fun w => f (future w)) (by fun_prop)
    simp_rw [Nat.add_zero,G.amp_mean] at H
    exact H
  have H (f : C(G.Rays k,ℝ)) (n : ℕ) :
      Tendsto (fun m => connCorr T Ω (v m f) (n+1)) atTop (𝓝 (connected μ f (n+1))) := by
    have ht := h.windows 0 (n+1)
      (F := fun w => f (past w) * f (delay (n+1) (future w))) (by fun_prop)
    simp_rw [Nat.add_zero,G.amp_delayed] at ht
    exact ht.sub ((hv f).pow 2)
  have bound (f : C(G.Rays k,ℝ)) (m n : ℕ) := physical_bound
    (G.ground k hb.le).vacuum_transfer (G.strict_positive k hb) hg (v m f) n
  constructor
  · exact fun _ => h.time
  · intro f g
    apply tendsto_nhds_unique (h0 f g)
    exact (h0 g f).congr' (Eventually.of_forall fun m => by simp only [mul_comm])
  · intro f n
    have ht := (h0 f f).sub ((hv f).pow 2)
    cases n with
    | zero =>
      refine ⟨ge_of_tendsto ht (Eventually.of_forall fun m => ?_), by simp⟩
      have hh := (bound f m 0).1
      rw [connCorr,pow_zero,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq] at hh
      exact hh.trans (sub_le_sub (G.average_sq (G.amp hb.le m f)) le_rfl)
    | succ n =>
      refine ⟨ge_of_tendsto (H f n) (Eventually.of_forall fun m => (bound f m (n+1)).1),
        le_of_tendsto_of_tendsto (H f n) (ht.mul_const _) (Eventually.of_forall fun m => ?_)⟩
      exact (bound f m (n+1)).2.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub (G.average_sq (G.amp hb.le m f)) le_rfl) (by positivity))

end SpatialGraph
end YangMills.OS
