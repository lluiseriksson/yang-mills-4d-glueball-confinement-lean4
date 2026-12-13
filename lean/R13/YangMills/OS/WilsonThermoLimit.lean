import YangMills.OS.WilsonLimitTransfer
import YangMills.OS.WilsonLimitPlaquette

/-!
# The subsequential thermodynamic limit in 3+1 lattice dimensions

The law is on all positive links of ℤ³ × ℤ. One spatial subsequence works
for every continuous test, with no countability restriction on the tests.
The reconstructed real transfer has a gap on its entire vacuum complement.
We assert neither uniqueness of the limit nor injectivity of the transfer.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory TwoSided Topology Filter
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096

namespace Thermo
variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

def Spatial (μ : ProbabilityMeasure (Config k)) : Prop :=
  ∀ (a : Lattice 3) (F : Config k → ℝ), Continuous F →
    expect μ (fun w => F (translate a w)) = expect μ F

omit [NeZero k] in
theorem spacetime (h : Massive μ) (hs : Spatial μ) (a : Lattice 3) (n : ℤ)
    (F : Config k → ℝ) (hf : Continuous F) :
    expect μ (fun w => F (translate a (move n w))) = expect μ F := by
  let f (t : ℤ) := expect μ (fun w => F (translate a (move t w)))
  have he (t : ℤ) : f (t+1) = f t := by
    have H := h.time (fun w => F (translate a (move t w))) (by fun_prop)
    have e (w : Config k) : move t (move 1 w) = move (t+1) w := by simp [move,add_assoc]
    simp_rw [e] at H
    exact H
  change f n = _
  induction n with
  | zero => simpa [f,move] using hs a F hf
  | succ i ih => exact (he _).trans ih
  | pred i ih => rw [← he, sub_add_cancel,ih]

def shiftTest (a : Lattice 3) : Test k →ₗ[ℝ] Test k where
  toFun f := ⟨fun p => f (fun e => p.1 (e.1+a,e.2),fun n =>
    (fun x => (p.2 n).1 (x+a),fun e => (p.2 n).2 (e.1+a,e.2))),by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The spatial representation, the time shift, and a fluctuation distinct
from the vacuum, in the same Hilbert space as the limiting correlations. -/
def SpatialTransfer (μ : ProbabilityMeasure (Config k)) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (j : Test k →ₗ[ℝ] H) (T : H →L[ℝ] H) (U : Lattice 3 → H ≃ₗᵢ[ℝ] H),
    DenseRange j ∧ TransferGap T (j 1) (1/2) ∧
    (∀ f, T (j f) = j (later f)) ∧ (∀ f, ⟪j 1,j f⟫ = mean μ f) ∧
    (∀ f g n, ⟪j f,(T ^ n) (j g)⟫ = reflected μ f g n) ∧
    (∀ c : ℝ, j (probe k) ≠ c • j 1) ∧
    (∀ a f, U a (j f) = j (shiftTest a f)) ∧
    (∀ v, U 0 v = v) ∧ (∀ a b v, U (a+b) v = U a (U b v)) ∧
    (∀ a, U a (j 1) = j 1) ∧ (∀ a v, T (U a v) = U a (T v))

theorem spatial_transfer (h : Massive μ) (hs : Spatial μ)
    (hp : 0 < connected μ (probe k) 0) : SpatialTransfer μ := by
  obtain ⟨H,ng,ip,cs,j,T,hd,hg,ht,he,hm⟩ := h.reconstruct
  let D : DenseTranslations j (Lattice 3) :=
    { dense := hd
      act := shiftTest
      zero := fun f => ContinuousMap.ext fun p => by simp [shiftTest]
      add := fun a b f => ContinuousMap.ext fun p => by simp [shiftTest,add_assoc,add_comm b a]
      norm := fun a f => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have h0 (g : Test k) : ‖j g‖^2 = reflected μ g g 0 := by
          simpa only [pow_zero,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq] using he g g 0
        rw [h0,h0]
        exact hs a (fun w => f (past w) * f (future w)) (by fun_prop) }
  refine ⟨H,ng,ip,cs,j,T,D.V,hd,hg,ht,hm,he,?_,D.V_apply,D.op_zero,D.op_add,?_,?_⟩
  · intro c hc
    have h0 := he (probe k) (probe k) 0
    rw [pow_zero,ContinuousLinearMap.one_apply,hc,real_inner_smul_left,real_inner_smul_right,
      hg.vacuum.inner_vacuum_self] at h0
    rw [connected,← h0,← hm,hc,real_inner_smul_right,hg.vacuum.inner_vacuum_self] at hp
    nlinarith
  · intro a
    exact D.V_apply a 1
  · intro a v
    refine hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro f
    rw [D.V_apply,ht,ht,D.V_apply]
    rfl

/-- The actual spatial side at index i is φ i + 2. -/
structure Limit (hb : 0 < β) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Config k)) : Prop where
  increasing : StrictMono φ
  weak : Tendsto (fun i => volume k hb.le (φ i+2)) atTop (𝓝 μ)
  spatial : Spatial μ
  massive : Massive μ
  variance : traceVariance k ≤ Real.exp (98*β)^2 * connected μ (probe k) 0

variable {hb : 0 < β} {φ : ℕ → ℕ}

theorem Limit.correlation (L : Limit hb φ μ) (F : Config k → ℝ) (hf : Continuous F) :
    Tendsto (fun i => expect (volume k hb.le (φ i+2)) F) atTop (𝓝 (expect μ F)) :=
  weak_expect L.weak hf

/-- Direct convergence of the normalized, finite, framed path integrals
for every continuous cylinder in a fixed time window. -/
theorem Limit.path (L : Limit hb φ μ) (l r : ℕ) (F : Config k → ℝ) (hf : Continuous F)
    (hloc : ∀ w, F (crop l r w) = F w) :
    Tendsto (fun i => ∫ p,
      F (periodic (move l ((torus 3 (φ i+2)).forward (r+l) p)))
        ∂(torus 3 (φ i+2)).pathGibbs k hb.le (r+l)) atTop (𝓝 (expect μ F)) := by
  exact (L.correlation F hf).congr' (Eventually.of_forall fun _ => volume_window hb.le l r F hf hloc)

theorem Limit.pair (L : Limit hb φ μ) (f g : Test k) (n : ℕ) :
    Tendsto (fun i => reflected (volume k hb.le (φ i+2)) f g n) atTop
      (𝓝 (reflected μ f g n)) :=
  L.correlation (fun w => f (past w) * g (delay n (future w))) (by fun_prop)

theorem Limit.positive (L : Limit hb φ μ) (f : Test k) (n : ℕ) : 0 ≤ reflected μ f f n :=
  L.massive.positive f n

theorem Limit.decay (L : Limit hb φ μ) (f : Test k) (n : ℕ) :
    |connected μ f n| ≤ connected μ f 0 * Real.exp (-(Real.log 2) * n) :=
  L.massive.decay f n

theorem Limit.translations (L : Limit hb φ μ) (a : Lattice 3) (n : ℤ)
    (F : Config k → ℝ) (hf : Continuous F) :
    expect μ (fun w => F (translate a (move n w))) = expect μ F :=
  spacetime L.massive L.spatial a n F hf

theorem Limit.nontrivial (L : Limit hb φ μ) : 0 < connected μ (probe k) 0 :=
  pos_of_mul_pos_right ((traceVariance_pos k).trans_le L.variance) (by positivity)

theorem Limit.transfer (L : Limit hb φ μ) : SpatialTransfer μ :=
  spatial_transfer L.massive L.spatial L.nontrivial

/-- Gap persistence holds for every weak subsequential limit. -/
theorem limit_of_tendsto (hk : 2 ≤ k) (hw : β ≤ Real.log (393/392) / 4) (hφ : StrictMono φ)
    (h : Tendsto (fun i => volume k hb.le (φ i+2)) atTop (𝓝 μ)) : Limit hb φ μ := by
  refine ⟨hφ,h,?_,massive_limit h (fun i => volume_massive hk hb hw (by omega)),?_⟩
  · intro a F hf
    exact tendsto_nhds_unique (weak_expect h (F := fun w => F (translate a w)) (by fun_prop))
      ((weak_expect h hf).congr' (Eventually.of_forall fun _ => (volume_spatial hb a hf).symm))
  · have hm := weak_expect h (F := fun w => probe k (future w)) (by fun_prop)
    have he := weak_expect h (F := fun w => probe k (past w) * probe k (delay 0 (future w)))
      (by fun_prop)
    exact ge_of_tendsto ((he.sub (hm.pow 2)).const_mul _) (Eventually.of_forall fun i =>
      volume_variance hk hb.le (N := φ i+2) (by omega))

end Thermo

open Thermo

/-- A common spatial subsequence for the full Wilson link law. See
`Thermo.Limit.path`, `.pair`, `.translations`, `.nontrivial` and `.transfer`. -/
theorem sun_3d_thermo_limit {k : ℕ} [NeZero k] {β : ℝ}
    (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < Real.log 2 ∧ ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Thermo.Config k)),
      Limit hb φ μ ∧ SpatialTransfer μ ∧
      ∀ (f : Test k) (n : ℕ), 0 ≤ reflected μ f f n ∧
        |connected μ f n| ≤ connected μ f 0 * Real.exp (-(Real.log 2) * n) := by
  obtain ⟨μ,φ,hφ,h⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => volume k hb.le (i+2))
  have L : Limit hb φ μ := limit_of_tendsto hk hw hφ h
  exact ⟨Real.log_pos (by norm_num),φ,μ,L,L.transfer,fun f n => ⟨L.positive f n,L.decay f n⟩⟩

end YangMills.OS.SpatialGraph
