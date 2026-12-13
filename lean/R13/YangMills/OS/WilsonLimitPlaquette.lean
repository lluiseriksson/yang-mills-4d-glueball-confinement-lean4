import YangMills.OS.WilsonLocalSupport

/-!
# A nonzero fluctuation survives the spatial limit

The unit square at time zero is the same cylinder for all volumes. Its
first link appears once even at side two. The one-link comparison bounds
the variance from below by a fixed positive multiple of Haar variance.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder Fin.CommRing
set_option synthInstance.maxSize 4096

variable {G : SpatialGraph} {k N : ℕ} [NeZero k] [NeZero N] {β : ℝ}

theorem Stationary.slice {hb : 0 ≤ β} {μ : ProbabilityMeasure (G.Paths k)}
    (h : G.Stationary hb μ) (f : C(G.Links k,ℝ)) :
    expect μ (fun w => f (w.1 0)) = ∫ x, (G.ground k hb).ψ.val x ^ 2 * f x ∂G.μ k := by
  have he := h 0 0 (fun w => f (w.1 0)) (by fun_prop)
  have hw (x : G.Links k) (u : G.Layers k 0) :
      G.weight hb 0 (x,u) = (G.ground k hb).ψ.val x := by simp [weight,pathLog,last]
  have hg (x : G.Links k) (u v : G.Tails k) : (glue x u v).1 0 = x := rfl
  change expect μ (fun w => f (w.1 0)) = _ at he
  rw [he]
  simp [cut,hg,hw,sq]

namespace Thermo

local instance dec (N : ℕ) [NeZero N] : DecidableEq (torus 3 N).E :=
  inferInstanceAs (DecidableEq (PosEdge 3 N))

/-- The oriented spatial unit square in the first two coordinate directions. -/
def square (x : Space k) : Color k :=
  x (0,0) * x (Pi.single 0 1,1) * (x (Pi.single 1 1,0))⁻¹ * (x (0,1))⁻¹

@[fun_prop] theorem square_cont : Continuous (square (k := k)) := by
  unfold square
  fun_prop

def probe (k : ℕ) [NeZero k] : Test k :=
  ⟨fun p => traceProbe k (square p.1), (traceProbe_continuous k).comp (square_cont.comp continuous_fst)⟩

def torusSquare (N k : ℕ) [NeZero N] [NeZero k] : C((torus 3 N).Links k,Color k) :=
  ⟨fun x => square (fun e => x (reduceEdge N e)),by fun_prop⟩

omit [NeZero k] in
theorem edge_ne (hN : 2 ≤ N) :
    reduceEdge N (Pi.single 1 1,0) ≠ reduceEdge N (0,0) := by
  intro he
  have h := congrArg (fun e : PosEdge 3 N => (e.val.source 1).val) he
  simp [reduceEdge,reduceSite,Nat.mod_eq_of_lt (show 1 < N by omega)] at h

theorem square_kick (hN : 2 ≤ N) (g : Color k) (x : (torus 3 N).Links k) :
    torusSquare N k ((torus 3 N).kick (reduceEdge N (0,0)) g * x) = g * torusSquare N k x := by
  have he (v : Lattice 3) : reduceEdge N (v,1) ≠ reduceEdge N (0,0) := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (congrArg (fun e : PosEdge 3 N => e.val.dir) h)
  simp only [torusSquare,ContinuousMap.coe_mk,square,Pi.mul_apply,kick,↓reduceIte]
  erw [if_neg (he (Pi.single 0 1)),if_neg (edge_ne hN),if_neg (he 0)]
  simp only [one_mul,mul_assoc]

theorem volume_haar (hb : 0 ≤ β) (hN : 2 ≤ N) (f : C(Color k,ℝ)) (hf : ∀ g, 0 ≤ f g) :
    (∫ g, f g ∂sunHaarProb k) ≤ Real.exp (98*β)^2 *
      expect (volume k hb N) (fun w => f (square (w.1 0))) := by
  rw [volume_expect hb (F := fun w => f (square (w.1 0))) (by fun_prop)]
  have he := (torusLaw_stationary (k := k) (N := N) hb).slice (f.comp (torusSquare N k))
  change _ ≤ _ * expect (torusLaw k hb N) (fun w => f.comp (torusSquare N k) (w.1 0))
  rw [he]
  exact (torus 3 N).loop_minorization hb (torus_load 3 N (reduceEdge N (0,0)))
    (torusSquare N k) (square_kick hN) f hf

theorem centered_square {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → ℝ) (hf : Continuous F) (a : ℝ) :
    (∫ x, (F x - a)^2 ∂μ) =
      (∫ x, F x * F x ∂μ) - 2*a*(∫ x, F x ∂μ) + a^2 := by
  simp_rw [show ∀ x, (F x - a)^2 = F x * F x - 2*a*F x + a^2 by intro x; ring]
  rw [integral_add (test_integrable (by fun_prop)) (integrable_const _),
    integral_sub (test_integrable (by fun_prop)) (test_integrable (by fun_prop)),
    integral_const_mul,integral_const,probReal_univ,one_smul]

theorem volume_variance (hk : 2 ≤ k) (hb : 0 ≤ β) (hN : 2 ≤ N) :
    traceVariance k ≤ Real.exp (98*β)^2 * connected (volume k hb N) (probe k) 0 := by
  let μ := volume k hb N
  let a := mean μ (probe k)
  let F (w : Config k) := traceProbe k (square (w.1 0))
  have hc : Continuous F := (traceProbe_continuous k).comp (by fun_prop)
  have hm : (∫ g, traceProbe k g ∂sunHaarProb k) = 0 := by
    unfold traceProbe
    rw [integral_div,fundamentalObservable_mean_zero k hk,zero_div]
  let f : C(Color k,ℝ) := ⟨fun g => (traceProbe k g - a)^2,
    ((traceProbe_continuous k).sub continuous_const).pow 2⟩
  have H := volume_haar hb hN f (fun _ => sq_nonneg _)
  change (∫ g, (traceProbe k g - a)^2 ∂sunHaarProb k) ≤
    Real.exp (98*β)^2 * (∫ w, (F w - a)^2 ∂(μ : Measure _)) at H
  rw [centered_square _ _ (traceProbe_continuous k),hm,mul_zero,sub_zero,
    centered_square _ _ hc, show (∫ w, F w ∂(μ : Measure _)) = a from rfl] at H
  change traceVariance k ≤ Real.exp (98*β)^2 * ((∫ w, F w * F w ∂(μ : Measure _)) - a^2)
  rw [show (∫ g, traceProbe k g * traceProbe k g ∂sunHaarProb k) = traceVariance k from rfl] at H
  refine (le_add_of_nonneg_right (sq_nonneg a)).trans (H.trans_eq ?_)
  ring

end Thermo
end YangMills.OS.SpatialGraph
