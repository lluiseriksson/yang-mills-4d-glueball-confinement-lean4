import YangMills.OS.WilsonTwoSided
import YangMills.OS.WilsonCutSwap

/-!
# Cutting the stationary path at any integer time

The two halves of the original pathGibbs integral meet at the same spatial
slice. Moving the cut exchanges the ends of one Wilson layer, with inversion
of all the shared time links in that layer.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonSlab TwoSided
open scoped WilsonCylinder
attribute [local instance] WilsonSlab.colorInv

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} (hb : 0 ≤ β)

omit [NeZero k] in
theorem gauge_mul (a b : G.Frame k) (x : G.Links k) :
    G.gauge a (G.gauge b x) = G.gauge (a*b) x := by
  funext e
  simp [gauge,mul_assoc]

abbrev Paths (k : ℕ) := World (G.Links k) (G.Frame k)
abbrev Rays (k : ℕ) := Half (G.Links k) (G.Frame k)

def weight (n : ℕ) (p : G.History k n) : ℝ :=
  ((G.ground k hb).eigenvalue ^ n)⁻¹ * Real.exp (G.pathLog β n p) *
    (G.ground k hb).ψ.val (G.last n p)

@[fun_prop] theorem continuous_weight (n : ℕ) : Continuous (G.weight (k := k) hb n) :=
  (continuous_const.mul (G.pathLog_continuous k β n).rexp).mul
    ((G.ground k hb).ψ.val.continuous.comp (G.last_continuous n))

theorem weight_cons {n : ℕ} (x : G.Links k) (z : G.Frame k × G.Links k) (v : G.Layers k n) :
    G.weight hb (n+1) (x,Fin.cons z v) =
      (G.ground k hb).eigenvalue⁻¹ * Real.exp (G.layerLog β x z) * G.weight hb n (z.2,v) := by
  simp only [weight, pathLog, last, tail, Fin.cons_zero, Fin.cons_succ, Real.exp_add,
    pow_succ, mul_inv_rev]
  ring

theorem layer_reverse (β : ℝ) (x y : G.Links k) (a : G.Frame k) :
    Real.exp (G.layerLog β x (a,y)) = Real.exp (G.layerLog β y (a⁻¹,x)) := by
  rw [layerLog, layerLog, G.wilson_frame, G.wilson_frame, G.wilson_symm k β x,
    ← G.wilson_gauge β a⁻¹ (G.gauge a y) x, G.gauge_mul, inv_mul_cancel]
  have h : G.gauge 1 y = y := by funext e; simp [gauge]
  rw [h]

def cut (l r : ℕ) (F : G.Paths k → ℝ) : ℝ :=
  ∫ x, ∫ u, ∫ v, G.weight hb l (x,u) * G.weight hb r (x,v) *
    F (glue x (pad u) (pad v)) ∂G.layerHaar k r ∂G.layerHaar k l ∂G.μ k

theorem cut_move (l r : ℕ) (F : G.Paths k → ℝ) (hf : Continuous F) :
    G.cut hb l (r+1) (fun w => F (move 1 w)) = G.cut hb (l+1) r F := by
  let L (x : G.Links k) (u : G.Layers k l) (v : G.Layers k (r+1)) :=
    G.weight hb l (x,u) * G.weight hb (r+1) (x,v) * F (move 1 (glue x (pad u) (pad v)))
  let R (y : G.Links k) (u : G.Layers k (l+1)) (v : G.Layers k r) :=
    G.weight hb (l+1) (y,u) * G.weight hb r (y,v) * F (glue y (pad u) (pad v))
  have hl (x : G.Links k) (u : G.Layers k l) : Continuous (L x u) := by
    unfold L
    exact (continuous_const.mul ((G.continuous_weight hb (r+1)).comp
      (continuous_const.prodMk continuous_id))).mul (hf.comp ((continuous_move 1).comp
        (continuous_glue continuous_const continuous_const (continuous_pad _))))
  have hr (y : G.Links k) : Continuous (fun u => ∫ v, R y u v ∂G.layerHaar k r) := by
    apply continuous_average _ (f := R y)
    unfold R
    apply Continuous.mul
    · fun_prop
    exact hf.comp (continuous_glue continuous_const
      ((continuous_pad _).comp continuous_fst) ((continuous_pad _).comp continuous_snd))
  let f (x : G.Links k) (u : G.Layers k l) (z : G.Frame k × G.Links k) (v : G.Layers k r) :=
    L x u (Fin.cons z v)
  have he (y : G.Links k) (z : G.Frame k × G.Links k) (u : G.Layers k l) (v : G.Layers k r) :
      f z.2 u (z.1⁻¹,y) v = R y (Fin.cons z u) v := by
    simp only [f,L,R,pad_cons,move_glue,inv_inv,G.weight_cons,G.layer_reverse β z.2 y]
    ring
  have hc : Continuous (fun p : ((G.Links k × (G.Frame k × G.Links k)) × G.Layers k l) ×
      G.Layers k r => f p.1.1.1 p.1.2 p.1.1.2 p.2) := by
    have hc : Continuous (fun p : ((G.Links k × (G.Frame k × G.Links k)) × G.Layers k l) ×
        G.Layers k r => (Fin.cons p.1.1.2 p.2 : G.Layers k (r+1))) := by
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; fun_prop
      | succ i => simp only [Fin.cons_succ]; fun_prop
    unfold f L
    apply Continuous.mul
    · exact ((G.continuous_weight hb l).comp
        (continuous_fst.fst.fst.prodMk continuous_fst.snd)).mul
          ((G.continuous_weight hb (r+1)).comp (continuous_fst.fst.fst.prodMk hc))
    exact hf.comp ((continuous_move 1).comp (continuous_glue continuous_fst.fst.fst
      ((continuous_pad _).comp continuous_fst.snd) ((continuous_pad _).comp hc)))
  have h := cut_swap (G.μ k) (vertexHaar G.V k) (G.layerHaar k l) (G.layerHaar k r) f hc
  simp_rw [he] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [] with x
    apply integral_congr_ae
    filter_upwards [] with u
    exact G.layers_succ (L x u) (hl x u)
  · apply integral_congr_ae
    filter_upwards [] with y
    exact (G.layers_succ _ (hr y)).symm

end YangMills.OS.SpatialGraph
