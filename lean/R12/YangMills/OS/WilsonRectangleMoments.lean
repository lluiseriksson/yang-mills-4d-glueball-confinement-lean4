import YangMills.OS.WilsonOpenMoments
import YangMills.OS.WilsonRectangleLegs

/-!
# Rectangles as time moments, including odd lengths

On a periodic spatial torus the two vertical sides are values of the
same ordered frame product. The torus may wrap the spatial walk any
number of times. Each fixed time moment passes to the R9 limit.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k N : ℕ} [NeZero N] {β : ℝ}

theorem forward_last (G : SpatialGraph) (n : ℕ) (p : G.History k n) :
    (G.forward n p).1 n = G.last n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,← ih]
    cases n with
    | zero =>
      change (pad p.2 0).2 = _
      rw [pad,dif_pos (by decide)]
      rfl
    | succ n =>
      change (pad p.2 (n+1)).2 = (pad (G.tail p).2 n).2
      rw [pad,pad,dif_pos (by omega),dif_pos (by omega)]
      rfl

namespace Thermo

def straight (x : Space k) : ℕ → Color k
  | 0 => 1
  | r+1 => straight x r * x (r • unitDir 0,0)

variable [NeZero k]

omit [NeZero k] in
@[fun_prop] theorem continuous_straight (R : ℕ) :
    Continuous (fun x : Space k => straight x R) := by
  induction R with
  | zero => exact continuous_const
  | succ r ih => exact ih.mul (continuous_apply _)

def torusLine (N k : ℕ) [NeZero N] [NeZero k] (R : ℕ) : C((torus 3 N).Links k,Color k) :=
  ⟨fun x => straight (fun e => x (reduceEdge N e)) R,by fun_prop⟩

omit [NeZero k] in
theorem leg_straight (w : Config k) (t : ℤ) (R : ℕ) :
    leg w (0,t) (some 0) R = straight (w.1 t) R := by
  induction R with
  | zero => rfl
  | succ r ih =>
    rw [leg_succ,ih,straight]
    simp [linkAt,component,read,basis]

theorem torusLine_gauge (R : ℕ) (a : (torus 3 N).Frame k) (x : (torus 3 N).Links k) :
    torusLine N k R ((torus 3 N).gauge a x) =
      a (reduceSite N 0) * torusLine N k R x * (a (reduceSite N (R • unitDir 0)))⁻¹ := by
  induction R with
  | zero =>
    change 1 = _ * (1 : Color k) * _
    simp
  | succ r ih =>
    have e (y : (torus 3 N).Links k) : torusLine N k (r+1) y =
        torusLine N k r y * y (reduceEdge N (r • unitDir 0,0)) := rfl
    rw [e,ih,e,add_smul,one_smul,show reduceSite N (r • unitDir 0 + unitDir 0) =
      (reduceSite N (r • unitDir 0)).shift 0 from reduce_shift _ _]
    change _ * (a (reduceSite N (r • unitDir 0)) * x _ *
      (a ((reduceSite N (r • unitDir 0)).shift 0))⁻¹) = _
    group

omit [NeZero k] in
theorem leg_timeProduct (x : Lattice 3) (t : ℤ) (n : ℕ) (p : (torus 3 N).History k n)
    (w : Config k) (h : ∀ i : Fin n, w.2 (t + i.val) x = (p.2 i).1 (reduceSite N x)) :
    leg w (x,t) none n = (torus 3 N).timeProduct n p (reduceSite N x) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [leg_first,timeProduct,Pi.mul_apply]
    have he : (x,t) + basis none = (x,t+1) := by simp [basis,up]
    rw [he,ih (t+1) ((torus 3 N).tail p)]
    · exact congrArg (· * _) (by simpa using h 0 : w.2 t x = _)
    · intro i
      simpa only [Fin.val_succ,Nat.cast_succ,add_comm (i.val : ℤ),← add_assoc] using h i.succ

omit [NeZero k] in
theorem leg_periodic (x : Lattice 3) (T : ℕ) (p : (torus 3 N).History k T) :
    leg (periodic ((torus 3 N).forward T p)) (x,0) none T =
      (torus 3 N).timeProduct T p (reduceSite N x) := by
  apply leg_timeProduct
  intro i
  rw [zero_add]
  change (pad p.2 i.val).1 _ = _
  rw [pad,dif_pos i.isLt]

omit [NeZero k] in
theorem static_transport (w : Config k) (R T : ℕ) :
    transport (rectangleWord 0 (some 0) none R T) w =
      straight (w.1 0) R * leg w (R • unitDir 0,0) none T *
        (straight (w.1 T) R)⁻¹ * (leg w (0,0) none T)⁻¹ := by
  have e : R • basis (some 0) = (R • unitDir 0,0) := by simp [basis]
  have d : T • basis none = (0,(T : ℤ)) := by simp [basis,up]
  rw [rectangle_transport,zero_add,zero_add,e,d,leg_straight,← leg_straight w 0 R]
  rfl

omit [NeZero k] in
theorem static_crop (w : Config k) (R T : ℕ) :
    transport (rectangleWord 0 (some 0) none R T) (crop 0 T w) =
      transport (rectangleWord 0 (some 0) none R T) w := by
  have ht : (crop 0 T w).1 T = w.1 T := by
    cases T with
    | zero => rfl
    | succ n =>
      change (pad _ n).2 = _
      rw [pad,dif_pos (by omega)]
      rfl
  have hl (x : Lattice 3) (n : ℕ) (hn : n ≤ T) :
      leg (crop 0 T w) (x,0) none n = leg w (x,0) none n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [leg_succ,leg_succ,ih (by omega)]
      have e : (x,(0 : ℤ)) + n • basis none = (x,(n : ℤ)) := by simp [basis,up]
      rw [e]
      change _ * (pad (fun i : Fin T => (future w).2 i) n).1 x = _ * w.2 n x
      rw [pad,dif_pos (show n < T from hn)]
      rfl
  rw [static_transport,static_transport,ht,hl _ T le_rfl,hl _ T le_rfl]
  rfl

theorem rectangle_periodic (R T : ℕ) (p : (torus 3 N).History k T) :
    (wilsonWord k (rectangleWord 0 (some 0) none R T)
      (periodic ((torus 3 N).forward T p))).re =
      traceProbe k (torusLine N k R p.1 *
        (torusLine N k R ((torus 3 N).transported T p))⁻¹) := by
  simp only [wilsonWord,ContinuousMap.coe_mk,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    static_transport,leg_periodic,transported,torusLine_gauge,mul_inv_rev,inv_inv,mul_assoc]
  simp only [periodic,forward_last]
  rfl

variable {μ : ProbabilityMeasure (Config k)} {hb : 0 < β} {φ : ℕ → ℕ}

theorem Limit.staticLoop_moment (L : Limit hb φ μ) (R T : ℕ) :
    Tendsto (fun m => (torus 3 (φ m+2)).openTrace hb.le (torusLine (φ m+2) k R) T)
      atTop (𝓝 (staticLoop μ R T).re) := by
  let W := wilsonWord k (rectangleWord 0 (some 0) none R T)
  rw [staticLoop,meanℂ_re μ W.continuous]
  have h := L.path 0 T (fun w => (W w).re) (by fun_prop)
    (fun w => by simp only [W,wilsonWord,ContinuousMap.coe_mk,static_crop])
  refine h.congr' (Eventually.of_forall fun m => ?_)
  have e (v : (torus 3 (φ m+2)).Paths k) : move 0 v = v := by simp [move]
  simp only [Nat.add_zero,Nat.cast_zero,e,W,rectangle_periodic,openTrace_eq]

theorem Limit.staticLoop_logConvex (L : Limit hb φ μ) (R T : ℕ) :
    (staticLoop μ R (T+1)).re ^ 2 ≤ (staticLoop μ R T).re * (staticLoop μ R (T+2)).re :=
  le_of_tendsto_of_tendsto ((L.staticLoop_moment R (T+1)).pow 2)
    ((L.staticLoop_moment R T).mul (L.staticLoop_moment R (T+2)))
    (Eventually.of_forall fun _ => openTrace_logConvex _ _ _ _)

end Thermo
end YangMills.OS.SpatialGraph
