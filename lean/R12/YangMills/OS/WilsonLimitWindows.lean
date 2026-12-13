import YangMills.OS.WilsonLoopBounds

/-! # Small one-step matrix elements and detection of spatial displacements -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder RealInnerProductSpace Fin.CommRing
set_option synthInstance.maxSize 4096

variable {k N : ℕ} [NeZero k] [NeZero N] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

local instance (N : ℕ) [NeZero N] : DecidableEq (torus 3 N).E := Thermo.dec N

def loop (f : C(Color k,ℝ)) : Test k := ⟨fun p => f (square p.1),by fun_prop⟩

def Central (f : C(Color k,ℝ)) := ∀ a g, f (a*g*a⁻¹) = f g

theorem loop_physical {f : C(Color k,ℝ)} (hc : Central f) : loop f ∈ physical k := by
  intro b x a y u
  change f (square (act b x)) = f (square x)
  rw [← hc (b 0) (square x)]
  apply congrArg f
  simp only [square,act,zero_add,add_comm (Pi.single 1 1 : Lattice 3) (Pi.single 0 1)]
  group

theorem loop_invariant {f : C(Color k,ℝ)} (hc : Central f) :
    f.comp (torusSquare N k) ∈ (torus 3 N).invariant k := by
  intro b x
  let s (x : (torus 3 N).Links k) : Space k := fun e => x (reduceEdge N e)
  let t : TimeLinks k := fun v => b (reduceSite N v)
  have he : s ((torus 3 N).gauge b x) = act t (s x) := by
    funext e
    unfold act t
    rw [reduce_shift]
    rfl
  change f (square (s ((torus 3 N).gauge b x))) = f (square (s x))
  rw [he]
  exact loop_physical hc t (s x) 1 1 1

def factor (β : ℝ) := Real.exp (98*β)^2

theorem factor_pos (β : ℝ) : 0 < factor β := by unfold factor; positivity

theorem volume_slice (hb : 0 ≤ β) (f : C(Space k,ℝ)) :
    expect (volume k hb N) (fun w => f (w.1 0)) =
    ∫ x, ((torus 3 N).ground k hb).ψ.val x ^ 2 * onSlice N f x ∂(torus 3 N).μ k := by
  rw [volume_expect hb (F := fun w => f (w.1 0)) (by fun_prop)]
  exact (torusLaw_stationary (N := N) hb).slice (onSlice N f)

theorem volume_step (hb : 0 ≤ β) (hN : 2 ≤ N)
    (f : C(Color k,ℝ)) (hf : ∀ x, 0 ≤ f x) (hc : Central f) :
    reflected (volume k hb N) (loop f) (loop f) 1 ≤
      factor β * (∫ g, f g ∂sunHaarProb k) * mean (volume k hb N) (loop f) := by
  let G := torus 3 N
  let R := G.ground k hb
  let u := f.comp (torusSquare N k)
  let c := factor β * (∫ g, f g ∂sunHaarProb k)
  change expect (volume k hb N) (fun w => f (square (w.1 0)) * f (square (w.1 1))) ≤
    c * expect (volume k hb N) (fun w => f (square (w.1 0)))
  rw [volume_expect hb (F := fun w => f (square (w.1 0)) * f (square (w.1 1))) (by fun_prop),
    volume_expect hb (F := fun w => f (square (w.1 0))) (by fun_prop)]
  change expect (torusLaw k hb N) (fun w => u (w.1 0) * u (w.1 1)) ≤
    c * expect (torusLaw k hb N) (fun w => u (w.1 0))
  rw [(torusLaw_stationary hb).one_step u (loop_invariant hc),(torusLaw_stationary hb).slice u,
    ← integral_const_mul]
  refine integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop)) ?_
  intro x
  have H := G.step_upper hb (torus_load 3 N (reduceEdge N (0,0))) (torusSquare N k)
    (square_kick hN) f hf x
  change (R.ψ.val x * u x) * step _ R.normalized (R.ψ.val * u) x ≤ c * (R.ψ.val x ^ 2 * u x)
  refine (mul_le_mul_of_nonneg_left H (mul_nonneg (R.pos x).le (hf _))).trans_eq ?_
  change (R.ψ.val x * u x) * (c * R.ψ.val x) = _
  ring


omit [NeZero k] in
theorem shifted_kick {a : Lattice 3} (ha : reduceSite N a ≠ 0)
    (hb : reduceSite N (Pi.single 1 1 + a) ≠ 0) (g : Color k) (x : (torus 3 N).Links k) :
    let G := torus 3 N
    let y := G.kick (reduceEdge N (0,0)) g * x
    square (fun e => y (reduceEdge N (e.1+a,e.2))) =
      square (fun e => x (reduceEdge N (e.1+a,e.2))) := by
  have he (v : Lattice 3) : reduceEdge N (v,1) ≠ reduceEdge N (0,0) := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (congrArg (fun e : PosEdge 3 N => e.val.dir) h)
  have hn (v : Lattice 3) (hv : reduceSite N v ≠ 0) :
      reduceEdge N (v,0) ≠ reduceEdge N (0,0) := by
    intro h
    apply hv
    have H := congrArg (fun e : PosEdge 3 N => e.val.source) h
    simpa [reduceEdge,reduceSite] using H
  simp only [square,Pi.mul_apply,kick,zero_add]
  erw [if_neg (hn a ha),if_neg (he (Pi.single 0 1+a)),if_neg (hn _ hb),if_neg (he a)]
  simp only [one_mul]

theorem volume_cross (h : 0 ≤ β) (hN : 2 ≤ N) (a : Lattice 3)
    (ha : reduceSite N a ≠ 0) (hb : reduceSite N (Pi.single 1 1 + a) ≠ 0)
    (f : C(Color k,ℝ)) (hf : ∀ x, 0 ≤ f x) :
    reflected (volume k h N) (shiftTest a (loop f)) (loop f) 0 ≤
      factor β * (∫ g, f g ∂sunHaarProb k) * mean (volume k h N) (shiftTest a (loop f)) := by
  let G := torus 3 N
  let R := G.ground k h
  let u : C(Space k,ℝ) := ⟨fun x => f (square (fun e => x (e.1+a,e.2))),by fun_prop⟩
  let v : C(Space k,ℝ) := ⟨fun x => f (square x),by fun_prop⟩
  let D : C(G.Links k,ℝ) := ⟨fun x => R.ψ.val x ^ 2 * onSlice N u x,by fun_prop⟩
  let e := reduceEdge N (0,0)
  have hd (g : Color k) (x : G.Links k) : D (G.kick e g * x) ≤ factor β * D x := by
    have H := G.local_psi h (torus_load 3 N e) (x := G.kick e g * x) (y := x)
      (fun i hi => by simp [kick,hi])
    have hs := pow_le_pow_left₀ (R.pos _).le H 2
    rw [mul_pow] at hs
    have he : onSlice N u (G.kick e g * x) = onSlice N u x :=
      congrArg f (shifted_kick ha hb g x)
    dsimp only [D,ContinuousMap.coe_mk]
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (hf _)
  change expect (volume k h N) (fun w => (u*v) (w.1 0)) ≤
    _ * expect (volume k h N) (fun w => u (w.1 0))
  rw [volume_slice h (u*v),volume_slice h u]
  have H := G.loop_upper e (torusSquare N k) (square_kick hN) D hd f hf
  simpa only [D,onSlice,ContinuousMap.coe_mk,ContinuousMap.mul_apply,torusSquare,mul_assoc]
    using H

omit [NeZero k] in
theorem eventually_distinct (hφ : StrictMono φ) {a : Lattice 3} (ha : a ≠ 0) :
    ∀ᶠ i in atTop, reduceSite (φ i+2) a ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  change a j ≠ 0 at hj
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop (a j).natAbs)] with i hi
  intro he
  have hz : (a j : Fin (φ i+2)) = 0 := congrFun he j
  have hd := (CharP.intCast_eq_zero_iff (Fin (φ i+2)) (φ i+2) (a j)).mp hz
  have h := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at h
  exact (not_le_of_gt (show (a j).natAbs < φ i+2 by omega))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hj) h)

theorem Limit.haar (L : Limit hb φ μ) (f : C(Color k,ℝ)) :
    (∫ g, f g ^ 2 ∂sunHaarProb k) ≤ factor β * reflected μ (loop f) (loop f) 0 := by
  refine ge_of_tendsto ((L.pair (loop f) (loop f) 0).const_mul _) (Eventually.of_forall fun i => ?_)
  have h := volume_haar hb.le (N := φ i+2) (by omega) (f^2) (fun x => sq_nonneg _)
  simp only [sq,ContinuousMap.mul_apply] at h
  simp only [sq,factor]
  exact h

theorem Limit.step (L : Limit hb φ μ) (f : C(Color k,ℝ))
    (hf : ∀ x, 0 ≤ f x) (hc : Central f) :
    reflected μ (loop f) (loop f) 1 ≤ factor β * (∫ g, f g ∂sunHaarProb k) * mean μ (loop f) :=
  le_of_tendsto_of_tendsto (L.pair _ _ _)
    ((L.correlation (fun w => loop f (future w)) (by fun_prop)).const_mul _)
    (Eventually.of_forall fun i => volume_step hb.le (N := φ i+2) (by omega) f hf hc)

theorem Limit.cross (L : Limit hb φ μ) {a : Lattice 3} (ha : a ≠ 0)
    (ha' : Pi.single 1 1 + a ≠ 0) (f : C(Color k,ℝ)) (hf : ∀ x, 0 ≤ f x) :
    reflected μ (shiftTest a (loop f)) (loop f) 0 ≤
      factor β * (∫ g, f g ∂sunHaarProb k) * mean μ (shiftTest a (loop f)) := by
  refine le_of_tendsto_of_tendsto (L.pair _ _ _)
    ((L.correlation (fun w => shiftTest a (loop f) (future w)) (by fun_prop)).const_mul _) ?_
  filter_upwards [eventually_distinct L.increasing ha,eventually_distinct L.increasing ha']
    with i hi hi'
  exact volume_cross hb.le (by omega) a hi hi' f hf

end YangMills.OS.SpatialGraph.Thermo
