import YangMills.OS.WilsonBoundaryEstimate
import YangMills.OS.WilsonLimitEnergy

/-!
# Why the choice of test space matters

A difference of open-link functions is nonzero at the reflection slice
and is killed by one time step. Its delay gives an explicit nonzero
Gauss-invariant test in the null space of the reflected form.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder RealInnerProductSpace Fin.CommRing
set_option synthInstance.maxSize 4096
variable {k N : ℕ} [NeZero k] [NeZero N] {β : ℝ} {hb : 0 < β}

theorem Stationary.killed {G : SpatialGraph} {μ : ProbabilityMeasure (G.Paths k)}
    (h : G.Stationary hb.le μ) (u : C(G.Links k,ℝ))
    (hu : G.average ((G.ground k hb.le).ψ.val * u) = 0) :
    let f : C(G.Rays k,ℝ) := ⟨fun p => u p.1,by fun_prop⟩
    reflected μ f f 2 = 0 := by
  intro f
  have he (m) : G.rayVector hb.le m f = 0 := by
    rw [rayVector,show G.amp hb.le m f = _ from G.amp_slice hb.le m u,hu,map_zero]
  have H := h.windows 0 (1+1) (F := fun w => f (past w) * f (delay (1+1) (future w))) (by fun_prop)
  simp_rw [Nat.add_zero,amp_delayed,he] at H
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr'
    (Eventually.of_forall fun _ => (inner_zero_left _).symm))

theorem average_difference (G : SpatialGraph) (h : 0 ≤ β) {e : G.E} (he : G.dst e ≠ G.src e)
    (F : C(Color k,ℝ)) (b : Color k) :
    G.average ((G.ground k h).ψ.val *
      ⟨fun x => F (x e) - F (b*x e),by fun_prop⟩) = 0 := by
  classical
  let R := G.ground k h
  let a : G.Frame k := fun i => if i = G.src e then b else 1
  apply Subtype.ext
  ext x
  let f (z : G.Frame k) := F (G.gauge z x e)
  have heq (z : G.Frame k) : F (b * G.gauge z x e) = f (a*z) := by
    simp [f,a,gauge,he,mul_assoc]
  have hf : Continuous f := by unfold f gauge; fun_prop
  change (∫ z, R.ψ.val (G.gauge z x) * (f z - F (b * G.gauge z x e)) ∂WilsonSlab.vertexHaar G.V k) = 0
  simp_rw [show ∀ z, R.ψ.val (G.gauge z x) = R.ψ.val x from fun z => R.ψ.property z x,heq]
  rw [integral_const_mul,integral_sub (test_integrable hf)
    (test_integrable (by fun_prop : Continuous (fun z => f (a*z)))),
    integral_mul_left_eq_self,sub_self,mul_zero]

namespace Thermo
local instance (N : ℕ) [NeZero N] : DecidableEq (torus 3 N).E := Thermo.dec N

def openLink (f : C(Color k,ℝ)) : Test k := ⟨fun p => f (p.1 (0,0)),by fun_prop⟩

theorem open_norm (hb : 0 ≤ β) (f : C(Color k,ℝ)) :
    (∫ g, f g * f g ∂sunHaarProb k) ≤ factor β *
      reflected (volume k hb N) (openLink f) (openLink f) 0 := by
  let e := reduceEdge N (0,0)
  let u : C(Space k,ℝ) := ⟨fun x => f (x (0,0)) * f (x (0,0)),by fun_prop⟩
  change _ ≤ factor β * expect (volume k hb N) (fun w => u (w.1 0))
  rw [volume_slice hb u]
  exact (torus 3 N).loop_minorization hb (torus_load 3 N e)
    ⟨fun x => x e,continuous_apply e⟩ (fun g x => by simp [kick])
    (f*f) (fun g => mul_self_nonneg _)

theorem open_killed (hb : 0 < β) (hN : 2 ≤ N) (F : C(Color k,ℝ)) (b : Color k) :
    reflected (volume k hb.le N) (openLink ⟨fun x => F x - F (b*x),by fun_prop⟩)
      (openLink ⟨fun x => F x - F (b*x),by fun_prop⟩) 2 = 0 := by
  let G := torus 3 N
  let e := reduceEdge N (0,0)
  have he : G.dst e ≠ G.src e := by
    intro he
    have H := congrArg (fun x : FinBox 3 N => (x 0).val) he
    change ((reduceSite N 0).shift 0 0).val = (reduceSite N 0 0).val at H
    simp [FinBox.shift,reduceSite,Nat.mod_eq_of_lt (show 1 < N by omega)] at H
  rw [volume_pair hb]
  exact (torusLaw_stationary (N := N) hb.le).killed (hb := hb) _ (G.average_difference hb.le he F b)

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

theorem Limit.gauge_mode (L : Limit hb φ μ) (hk : 2 ≤ k) :
    ∃ f : Test k, 0 < reflected μ f f 0 ∧ reflected μ f f 2 = 0 ∧
      later f ∈ physical k ∧ later f ≠ 0 := by
  obtain ⟨b,hb'⟩ := trace_interval hk (t := 0) ⟨le_rfl,zero_le_one⟩
  let F : C(Color k,ℝ) := ⟨traceProbe k, traceProbe_continuous k⟩
  let g : C(Color k,ℝ) := ⟨fun x => F x - F (b*x),by fun_prop⟩
  have h₁ : traceProbe k 1 = 1 := by
    unfold traceProbe fundamentalObservable
    rw [sunHaarProb_trace_re_nontrivial, div_self (by exact_mod_cast NeZero.ne k)]
  have hg : g 1 ≠ 0 := by
    change traceProbe k 1 - traceProbe k (b*1) ≠ 0
    rw [mul_one,h₁]
    intro he
    rw [show traceProbe k b = 1 by linarith] at hb'
    linarith
  let f := openLink g
  refine ⟨f,?_,?_,physical_later _,fun e => hg (DFunLike.congr_fun e (1 : Positive k))⟩
  · have H : (∫ x, g x * g x ∂sunHaarProb k) ≤ factor β * reflected μ f f 0 :=
      ge_of_tendsto ((L.pair f f 0).const_mul _) (Eventually.of_forall fun i =>
        open_norm (N := φ i+2) hb.le g)
    letI : Measure.IsHaarMeasure (sunHaarProb k) := by unfold sunHaarProb; infer_instance
    have h := integral_pos_of_integrable_nonneg_nonzero (μ := sunHaarProb k) (x := 1)
      (g.continuous.mul g.continuous) (test_integrable (by fun_prop)) (fun _ => mul_self_nonneg _)
      (mul_ne_zero hg hg)
    exact pos_of_mul_pos_right (h.trans_le H) (factor_pos β).le
  · exact tendsto_nhds_unique (L.pair f f 2) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (open_killed hb (N := φ i+2) (by omega) F b).symm))

theorem Reconstruction.gauge_mode {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : Reconstruction μ H) (L : Limit hb φ μ) (hk : 2 ≤ k) :
    ∃ f : Test k, A.j f ≠ 0 ∧ A.T (A.j f) = 0 ∧
      ∃ g : physical k, g ≠ 0 ∧ A.state g = 0 := by
  obtain ⟨f,hp,he,hf,hn⟩ := L.gauge_mode hk
  rw [← A.norm_sq] at hp
  rw [← A.pair,pow_two,ContinuousLinearMap.mul_apply,← A.gap.vacuum.symm] at he
  have ht := inner_self_eq_zero.mp he
  refine ⟨f,fun e => by simp [e] at hp,ht,⟨_,hf⟩,fun e => hn (congrArg Subtype.val e),?_⟩
  rw [A.time] at ht
  exact Subtype.ext ht

end Thermo
end YangMills.OS.SpatialGraph
