import YangMills.OS.WilsonBoundary
import YangMills.OS.WilsonMonomial

/-!
# A uniform estimate at the reflection plane

For fixed products of spatial matrix entries times a continuous tail
test, the reflected pairing against a physical test is small when its
one-step quadratic form is small and its zero-step norm is bounded.
The constants are independent of both window sizes.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable {k N : ℕ} [NeZero k] [NeZero N] {β : ℝ} (hb : 0 < β)

omit [NeZero k] in
theorem onRay_fixed {f : Test k} (h : f ∈ physical k) :
    (torus 3 N).BoundaryFixed (onRay N f) := by
  let G := torus 3 N
  let s (x : G.Links k) : Space k := fun e => x (reduceEdge N e)
  let t (a : G.Frame k) : TimeLinks k := fun v => a (reduceSite N v)
  intro b x a y u
  have he : s (G.gauge b x) = act (t b) (s x) := by
    funext e
    unfold act t
    rw [reduce_shift]
    rfl
  have hu (z : G.Frame k) : (fun n => (t (prepend (z,y) u n).1,s (prepend (z,y) u n).2)) =
      prepend (t z,s y) (fun n => (t (u n).1,s (u n).2)) := by funext n; cases n <;> rfl
  change f (s (G.gauge b x),fun n => (t (prepend (b*a,y) u n).1,s (prepend (b*a,y) u n).2)) =
    f (s x,fun n => (t (prepend (a,y) u n).1,s (prepend (a,y) u n).2))
  rw [he,hu,hu]
  exact h (t b) _ (t a) _ _


theorem amp_control (G : SpatialGraph) (m : ℕ) (u : C(G.Links k,ℝ)) (g : C(G.Tails k,ℝ))
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ v, |g v| ≤ B) (f : C(G.Links k,ℝ)) :
    (∫ x, f x * G.amp hb.le (m+1) ⟨fun p => u p.1 * g p.2, by fun_prop⟩ x ∂G.μ k)^2 ≤
      G.quad hb (f*u) * B^2 := by
  obtain ⟨d,hd,he⟩ := G.amp_tail hb.le m u g hB hg
  let R := G.ground k hb.le
  let μ := G.μ k
  rw [he]
  have e : (∫ x, f x * (u * step μ R.normalized d) x ∂μ) =
      ⟪inc μ (step μ R.normalized (f*u)),inc μ d⟫ := by
    rw [step_symm μ R.symmetric,inner_inc]
    simp only [ContinuousMap.mul_apply,mul_assoc]
  rw [e]
  refine (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm _ _) 2).trans ?_)
  rw [mul_pow]
  exact mul_le_mul (G.step_quad hb _) (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (sq_nonneg _) (G.quad_nonneg hb _)

theorem amp_quad (G : SpatialGraph) (m : ℕ) {f : C(G.Rays k,ℝ)} (hf : G.BoundaryFixed f) :
    G.quad hb (G.amp hb.le (m+1) f) =
      ⟪G.rayVector hb.le (m+1) f,G.transfer k hb.le (G.rayVector hb.le (m+1) f)⟫ := by
  let a : G.invariant k := ⟨_,G.amp_fixed hb.le m hf⟩
  have he : G.rayVector hb.le (m+1) f = G.vector k a :=
    congrArg (G.vector k) (G.average_id a)
  rw [he,vector,transfer, Ground.matrix_element,quad,Ground.normalized,map_smul,smul_eq_mul]

theorem volume_pair (f g : Test k) (n : ℕ) :
    reflected (volume k hb.le N) f g n = reflected (torusLaw k hb.le N) (onRay N f) (onRay N g) n := by
  unfold reflected
  rw [volume_expect hb.le (F := fun w => f (past w) * g (delay n (future w))) (by fun_prop)]
  simp only [onRay,ContinuousMap.coe_mk,periodic_delay]
  rfl

theorem volume_control (u : C(Space k,ℝ)) (g : C(Tail k,ℝ)) {ε C : ℝ}
    (h : ∀ (f : C((torus 3 N).Links k,ℝ)), (torus 3 N).quad hb (f * onSlice N u) ≤
      ε * ‖inc ((torus 3 N).μ k) f‖^2 + C * (torus 3 N).quad hb f)
    {f : Test k} (hf : f ∈ physical k) :
    let ν := volume k hb.le N
    reflected ν f (product u g) 0 ^ 2 ≤
      (ε * reflected ν f f 0 + C * reflected ν f f 1) * ‖g‖^2 := by
  dsimp only
  rw [volume_pair hb,volume_pair hb,volume_pair hb]
  let G := torus 3 N
  let F := onRay N f
  let a (m : ℕ) := G.amp hb.le (m+1) F
  have h₀ (r : C(G.Rays k,ℝ)) :
      Tendsto (fun m => ∫ x, a m x * G.amp hb.le (m+1) r x ∂G.μ k) atTop
        (𝓝 (reflected (torusLaw k hb.le N) F r 0)) := by
    have H := (torusLaw_stationary (k := k) (N := N) hb.le).windows 1 1
      (F := fun w => F (past w) * r (future w)) (by fun_prop)
    simp_rw [amp_pair] at H
    exact H
  have h₁ : Tendsto (fun m => G.quad hb (a m)) atTop
      (𝓝 (reflected (torusLaw k hb.le N) F F 1)) := by
    have H := (torusLaw_stationary (k := k) (N := N) hb.le).windows 1 (1+(0+1))
      (F := fun w => F (past w) * F (delay (0+1) (future w))) (by fun_prop)
    simp_rw [← Nat.add_assoc,amp_delayed] at H
    norm_num only [Nat.zero_add,pow_one] at H
    exact H.congr' (Eventually.of_forall fun m => (amp_quad hb G m (onRay_fixed hf)).symm)
  refine le_of_tendsto_of_tendsto ((h₀ (onRay N (product u g))).pow 2)
    ((((h₀ F).const_mul ε).add (h₁.const_mul C)).mul_const _) (Eventually.of_forall fun m => ?_)
  have ht := amp_control hb G m (onSlice N u) (onTail N g) (norm_nonneg g)
    (fun _ => g.norm_coe_le_norm _) (a m)
  have he := h (a m)
  rw [← real_inner_self_eq_norm_sq,inner_inc] at he
  exact ht.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

variable {hb} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

theorem Limit.control (L : Limit hb φ μ) (u : C(Space k,ℝ))
    (hu : u ∈ Submonoid.closure (Set.range coord)) (g : C(Tail k,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ f ∈ physical k, reflected μ f (product u g) 0 ^ 2 ≤
      (ε * reflected μ f f 0 + C * reflected μ f f 1) * ‖g‖^2 := by
  obtain ⟨C,_,h⟩ := quad_monomial hb u hu hε
  refine ⟨C,fun f hf => le_of_tendsto_of_tendsto ((L.pair f (product u g) 0).pow 2)
    ((((L.pair f f 0).const_mul ε).add ((L.pair f f 1).const_mul C)).mul_const _)
    (Eventually.of_forall fun i => volume_control hb u g (h (φ i+2)) hf)⟩

end YangMills.OS.SpatialGraph.Thermo
