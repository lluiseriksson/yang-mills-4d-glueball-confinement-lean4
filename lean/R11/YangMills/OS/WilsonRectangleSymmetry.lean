import YangMills.OS.WilsonRectangleLegs

/-!
# Orientation and reality of rectangular means

Permutation and translation reduce all rectangles to a fixed space-time
plane. Reflection of the time side reverses the contour up to a cyclic
shift. Interchanging the side lengths then preserves the real mean.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ}

namespace LatticeFrame
variable (f : LatticeFrame)

theorem displacement_basis (i : Axis) :
    f.displacement (basis i) = if i ∈ f.reversed then -basis (f.axes i) else basis (f.axes i) := by
  apply point_ext
  intro j
  have hn (z : Point) (j : Axis) : coordAt (-z) j = -coordAt z j := by cases j <;> rfl
  by_cases h : i ∈ f.reversed <;> by_cases e : j = f.axes i <;>
    simp [displacement,coord_basis,hn,h,e,Equiv.symm_apply_eq]

theorem displacement_nsmul (i : Axis) (n : ℕ) :
    f.displacement (n • basis i) = n • f.displacement (basis i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_smul,one_smul,displacement_add,ih,add_smul,one_smul]

theorem leg_forward (w : Config k) (x : Point) {i : Axis} (hi : i ∉ f.reversed) (n : ℕ) :
    leg (f.field w) x i n = leg w (f.displacement x + f.origin) (f.axes i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [leg_succ,ih,link_field,if_neg hi,displacement_add,displacement_nsmul,
      displacement_basis,if_neg hi,add_right_comm,leg_succ]

theorem leg_backward (w : Config k) {i : Axis} (hi : i ∈ f.reversed) (n : ℕ)
    (x y : Point) (h : f.displacement x + f.origin = y + n • basis (f.axes i)) :
    leg (f.field w) x i n = (leg w y (f.axes i) n)⁻¹ := by
  induction n generalizing x with
  | zero => exact (inv_one.symm : (1 : Color k) = 1⁻¹)
  | succ n ih =>
    rw [add_smul,one_smul,← add_assoc] at h
    rw [leg_first,link_field,if_pos hi,h,add_sub_cancel_right,leg_succ,mul_inv_rev]
    congr 1
    apply ih
    rw [displacement_add,displacement_basis,if_pos hi,add_right_comm,h,add_neg_cancel_right]

end LatticeFrame

variable [NeZero k] {μ : ProbabilityMeasure (Config k)}

private theorem frame_mean (hs : Hypercubic μ) (f : LatticeFrame) (ls : List Letter) :
    meanℂ μ (fun w => wilsonWord k ls (f.field w)) = meanℂ μ (wilsonWord k ls) := by
  rw [← f.word_mean hs ls]
  simp only [wilsonWord,ContinuousMap.coe_mk,f.transport_map]

theorem rectangleMean_eq (hs : Hypercubic μ) (x : Point) {i j : Axis} (hij : i ≠ j) (a b : ℕ) :
    meanℂ μ (wilsonWord k (rectangleWord x i j a b)) = staticLoop μ a b := by
  let p := Equiv.swap (some (0 : Fin 3)) i
  let f : LatticeFrame := ⟨x,p.trans (Equiv.swap (p none) j),∅⟩
  have hi : f.axes (some 0) = i := by
    have e : i ≠ p none := by simpa [p] using
      (Equiv.swap (some (0 : Fin 3)) i).injective.ne (show some 0 ≠ none by decide)
    exact (congrArg (Equiv.swap (p none) j) (Equiv.swap_apply_left _ _)).trans
      (Equiv.swap_apply_of_ne_of_ne e hij)
  have hj : f.axes none = j := Equiv.swap_apply_left _ _
  have hn (d : Axis) : d ∉ f.reversed := Finset.notMem_empty _
  unfold staticLoop
  rw [← frame_mean hs f (rectangleWord 0 (some 0) none a b)]
  simp only [wilsonWord,ContinuousMap.coe_mk,rectangle_transport,f.leg_forward _ _ (hn (some 0)),
    f.leg_forward _ _ (hn none),
    zero_add,LatticeFrame.displacement_zero,LatticeFrame.displacement_nsmul,
    LatticeFrame.displacement_basis,hn,↓reduceIte,hi,hj,show f.origin = x from rfl,
    add_comm (a • basis i) x,add_comm (b • basis j) x]

omit [NeZero k] in
private theorem mean_conj (F : Config k → ℂ) :
    meanℂ μ (fun w => starRingEnd ℂ (F w)) = starRingEnd ℂ (meanℂ μ F) := integral_conj

omit [NeZero k] in
private theorem inv_trace (g : Color k) :
    (g⁻¹).val.trace / (k : ℂ) = starRingEnd ℂ (g.val.trace / (k : ℂ)) := by
  change (star g : Color k).val.trace / (k : ℂ) = _
  rw [Matrix.specialUnitaryGroup.coe_star,Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose,map_div₀,map_natCast]
  rfl

theorem staticLoop_real (hs : Hypercubic μ) (R T : ℕ) :
    starRingEnd ℂ (staticLoop μ R T) = staticLoop μ R T := by
  let i : Axis := some 0
  let j : Axis := none
  let f : LatticeFrame := ⟨T • basis j,Equiv.refl _,{j}⟩
  have hi : i ∉ f.reversed := by simp [f,i,j]
  have hj : j ∈ f.reversed := by simp [f]
  have e (w : Config k) :
      wilsonWord k (rectangleWord 0 i j R T) (f.field w) =
        starRingEnd ℂ (wilsonWord k (rectangleWord 0 i j R T) w) := by
    have ei : f.axes i = i := rfl
    have ej : f.axes j = j := rfl
    have eo : f.origin = T • basis j := rfl
    have hb (x : Point) (hx : f.displacement x = x) :=
      f.leg_backward w hj T x x (by rw [hx,eo,ej])
    simp only [wilsonWord,ContinuousMap.coe_mk,← inv_trace,rectangle_transport,zero_add,
      hb 0 f.displacement_zero,hb (R • basis i) (by
        rw [f.displacement_nsmul,f.displacement_basis,if_neg hi,ei]),
      f.leg_forward _ _ hi,f.displacement_zero,zero_add,f.displacement_nsmul,
      f.displacement_basis,if_pos hj,ei,ej,eo,smul_neg,neg_add_cancel,inv_inv,mul_inv_rev]
    have cyc (a b : Color k) : (a*b).val.trace = (b*a).val.trace :=
      Matrix.trace_mul_comm a.val b.val
    rw [cyc]
    simp only [mul_assoc]
  have m := frame_mean hs f (rectangleWord 0 i j R T)
  simp_rw [e] at m
  rw [mean_conj] at m
  exact m

theorem staticLoop_swap (hs : Hypercubic μ) (R T : ℕ) :
    staticLoop μ T R = staticLoop μ R T := by
  rw [← rectangleMean_eq hs 0 (i := none) (j := some 0) (by decide),
    ← staticLoop_real hs R T]
  unfold staticLoop
  rw [← mean_conj]
  unfold meanℂ
  apply integral_congr_ae
  filter_upwards [] with w
  simp only [wilsonWord,ContinuousMap.coe_mk,← inv_trace,rectangle_transport,mul_inv_rev,
    inv_inv,mul_assoc]

end YangMills.OS.SpatialGraph.Thermo
