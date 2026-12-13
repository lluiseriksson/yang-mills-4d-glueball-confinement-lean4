import YangMills.OS.WilsonPathCut

/-!
# Transported endpoints on a finite Wilson graph

Carry the last slice back through the ordered temporal frames. This
retains the endpoint color indices, so the kernel acts on all continuous
slice tests, including matrix entries of open spatial paths.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonSlab
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ}

def timeProduct : (n : ℕ) → G.History k n → G.Frame k
  | 0, _ => 1
  | n+1, p => (p.2 0).1 * timeProduct n (G.tail p)

omit [NeZero k] in
@[fun_prop] theorem continuous_timeProduct (n : ℕ) :
    Continuous (G.timeProduct (k := k) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ((continuous_apply _).comp continuous_snd).fst.mul (ih.comp (G.tail_continuous n))

def transported : (n : ℕ) → G.History k n → G.Links k :=
  fun n p => G.gauge (G.timeProduct n p) (G.last n p)

@[fun_prop] theorem continuous_transported (n : ℕ) :
    Continuous (G.transported (k := k) n) := by
  unfold transported gauge
  have := G.last_continuous (k := k) n
  fun_prop

abbrev openStep (k : ℕ) [NeZero k] (hb : 0 ≤ β) :=
  step (G.μ k) (G.ground k hb).normalized

theorem open_layer (hb : 0 ≤ β) (f : C(G.Links k,ℝ)) (x : G.Links k) (b : G.Frame k) :
    (∫ z, (G.ground k hb).eigenvalue⁻¹ * Real.exp (G.layerLog β x z) *
        f (G.gauge (b*z.1) z.2) ∂(vertexHaar G.V k).prod (G.μ k)) =
      G.openStep k hb f (G.gauge b x) := by
  let R := G.ground k hb
  rw [integral_prod (fun z => R.eigenvalue⁻¹ * Real.exp (G.layerLog β x z) *
    f (G.gauge (b*z.1) z.2)) (test_integrable (Continuous.mul
    (continuous_const.mul (G.layer_continuous β x).rexp)
    (f.continuous.comp (by unfold gauge; fun_prop))))]
  have e (a : G.Frame k) :
      (∫ y, R.eigenvalue⁻¹ * Real.exp (G.layerLog β x (a,y)) *
        f (G.gauge (b*a) y) ∂G.μ k) = G.openStep k hb f (G.gauge b x) := by
    rw [openStep,step_apply,← G.gauge_integral (b*a)
      (fun y => R.normalized (G.gauge b x,y) * f y)]
    simp only [layerLog,G.wilson_frame,Ground.normalized,ContinuousMap.smul_apply,
      smul_eq_mul,← G.gauge_mul,G.wilson_gauge]
  simp only [e]
  simp

/-- The extra frame b allows induction after peeling off the first layer. -/
theorem open_layers (hb : 0 ≤ β) (f : C(G.Links k,ℝ)) (n : ℕ)
    (x : G.Links k) (b : G.Frame k) :
    (∫ u, G.weight hb n (x,u) * f (G.gauge b (G.transported n (x,u))) ∂G.layerHaar k n) =
      ((G.openStep k hb ^ n) ((G.ground k hb).ψ.val * f)) (G.gauge b x) := by
  induction n generalizing x b with
  | zero =>
    have e : G.gauge 1 x = x := by funext i; simp [gauge]
    simp [weight,pathLog,last,transported,timeProduct,e,(G.ground k hb).ψ.property b x]
  | succ n ih =>
    rw [G.layers_succ (n := n) (fun u => G.weight hb (n+1) (x,u) *
      f (G.gauge b (G.transported (n+1) (x,u)))) (by unfold gauge; fun_prop)]
    have e (z : G.Frame k × G.Links k) (u : G.Layers k n) :
        G.gauge b (G.transported (n+1) (x,Fin.cons z u)) =
          G.gauge (b*z.1) (G.transported n (z.2,u)) := by
      simp only [transported,timeProduct,last,tail,Fin.cons_zero,Fin.cons_succ,G.gauge_mul,mul_assoc]
    simp only [e,G.weight_cons,mul_assoc,integral_const_mul,ih]
    rw [pow_succ',Module.End.mul_apply]
    simpa only [mul_assoc,integral_const_mul] using
      G.open_layer hb ((G.openStep k hb ^ n) ((G.ground k hb).ψ.val * f)) x b

def openMoment (hb : 0 ≤ β) (f : C(G.Links k,ℝ)) (n : ℕ) :=
  let v := (G.ground k hb).ψ.val * f
  ⟪inc (G.μ k) v,inc (G.μ k) ((G.openStep k hb ^ n) v)⟫

theorem transported_pair (hb : 0 ≤ β) (f : C(G.Links k,ℝ)) (n : ℕ) :
    (∫ p, f p.1 * f (G.transported n p) ∂G.pathGibbs k hb n) = G.openMoment hb f n := by
  let R := G.ground k hb
  rw [pathGibbs,integral_tilted,G.graph_partition]
  have e (p : G.History k n) :
      (Real.exp (G.vacuumLog hb n p) / R.eigenvalue^n) • (f p.1 * f (G.transported n p)) =
        (R.ψ.val * f) p.1 * (G.weight hb n p * f (G.transported n p)) := by
    rw [G.vacuum_density,smul_eq_mul,weight,ContinuousMap.mul_apply]
    unfold R
    ring
  conv_lhs => arg 2; ext p; exact e p
  rw [integral_prod (fun p => (R.ψ.val * f) p.1 * (G.weight hb n p * f (G.transported n p)))
    (test_integrable (by fun_prop))]
  have h (x : G.Links k) : G.gauge 1 x = x := by funext i; simp [gauge]
  unfold openMoment
  simp only [inner_inc,integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [show (∫ u, G.weight hb n (x,u) * f (G.transported n (x,u)) ∂G.layerHaar k n) =
    ((G.openStep k hb ^ n) (R.ψ.val * f)) x by simpa only [h] using G.open_layers hb f n x 1]

end YangMills.OS.SpatialGraph
