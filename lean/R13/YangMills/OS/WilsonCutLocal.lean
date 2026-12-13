import YangMills.OS.WilsonLimitWindows

/-! # Removing the two Wilson layers adjacent to a cut

Once the two layer actions have been removed, the middle spatial slice
and its outgoing temporal frame admit independent Haar translations.
The endpoint wave functions remain in the two tails.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ}

def middle (x : G.Links k) (a : G.Frame k) : G.Paths k :=
  (fun t => if t = 0 then x else 1, fun t => if t = 0 then a else 1)

def adjacent (β : ℝ) (w : G.Paths k) : ℝ :=
  G.layerLog β (w.1 (-1)) (w.2 (-1),w.1 0) +
  G.layerLog β (w.1 0) (w.2 0,w.1 1)

@[fun_prop] theorem continuous_adjacent (β : ℝ) :
    Continuous (G.adjacent (k := k) β) := by
  unfold adjacent layerLog
  exact ((WilsonSlab.logWeight_continuous _ _ _ _ _).comp (by fun_prop)).add
    ((WilsonSlab.logWeight_continuous _ _ _ _ _).comp (by fun_prop))

def firstFrame (n : ℕ) (b : G.Frame k) : G.Layers k (n+1) :=
  fun i => (if i = 0 then b else 1,1)

omit [NeZero k] in
theorem pad_firstFrame (n : ℕ) (b : G.Frame k) (v : G.Layers k (n+1)) :
    pad (G.firstFrame n b * v) =
      fun i => ((if i = 0 then b else 1) * (pad v i).1, (pad v i).2) := by
  funext i
  cases i with
  | zero => apply Prod.ext <;> simp [pad,firstFrame]
  | succ i =>
    by_cases h : i+1 < n+1
    · simp [pad,firstFrame,h,Fin.ext_iff]
    · simp [pad,h]; rfl

omit [NeZero k] in
theorem glue_middle (n : ℕ) (y : G.Links k) (b : G.Frame k)
    (x : G.Links k) (u v : G.Layers k (n+1)) :
    glue (y*x) (pad u) (pad (G.firstFrame n b * v)) =
      G.middle y b * glue x (pad u) (pad v) := by
  rw [G.pad_firstFrame]
  apply Prod.ext
  · funext t
    cases t with
    | ofNat i =>
      cases i with
      | zero => rfl
      | succ i =>
        change (pad v i).2 = (if Int.ofNat (i+1) = 0 then y else 1) * (pad v i).2
        rw [if_neg (by change ((i : ℤ)+1) ≠ 0; omega : Int.ofNat (i+1) ≠ 0),one_mul]
    | negSucc i => simp [middle,glue]
  · funext t
    cases t with
    | ofNat i =>
      change (if i = 0 then b else 1) * (pad v i).1 =
        (if Int.ofNat i = 0 then b else 1) * (pad v i).1
      simp
    | negSucc i => simp [middle,glue]

theorem remove_adjacent (hb : 0 ≤ β) (n : ℕ) (x : G.Links k) (u v : G.Layers k (n+1)) :
    G.weight hb (n+1) (x,u) * G.weight hb (n+1) (x,v) *
      Real.exp (-G.adjacent β (glue x (pad u) (pad v))) =
    ((G.ground k hb).eigenvalue⁻¹)^2 *
      (G.weight hb n (G.tail (x,u)) * G.weight hb n (G.tail (x,v))) := by
  have he : G.adjacent β (glue x (pad u) (pad v)) =
      G.layerLog β x (u 0) + G.layerLog β x (v 0) := by
    have hr := Real.exp_injective (G.layer_reverse β x (u 0).2 (u 0).1)
    rw [hr]
    rfl
  rw [he,neg_add,Real.exp_add,Real.exp_neg,Real.exp_neg]
  simp only [weight,pathLog,last,Real.exp_add,pow_succ,mul_inv_rev]
  have h₁ := (Real.exp_pos (G.layerLog β x (u 0))).ne'
  have h₂ := (Real.exp_pos (G.layerLog β x (v 0))).ne'
  field_simp

theorem cut_middle (hb : 0 ≤ β) (n : ℕ) (y : G.Links k) (b : G.Frame k)
    (F : G.Paths k → ℝ) :
    G.cut hb (n+1) (n+1) (fun w => Real.exp (-G.adjacent β w) * F (G.middle y b * w)) =
    G.cut hb (n+1) (n+1) (fun w => Real.exp (-G.adjacent β w) * F w) := by
  have ht (x : G.Links k) (v : G.Layers k (n+1)) :
      G.tail (y*x,G.firstFrame n b * v) = G.tail (x,v) := by
    simp [tail,firstFrame]; funext i; exact one_mul _
  unfold cut
  simp_rw [← mul_assoc (_ * _) (Real.exp _),G.remove_adjacent]
  conv_rhs => rw [← integral_mul_left_eq_self _ y]
  apply integral_congr_ae
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [] with u
  conv_rhs => rw [← integral_mul_left_eq_self _ (G.firstFrame n b)]
  simp_rw [G.glue_middle, ht]
  rfl

variable {G} {hb : 0 ≤ β} {μ : ProbabilityMeasure (G.Paths k)}

theorem Stationary.middle (h : G.Stationary hb μ) (y : G.Links k) (b : G.Frame k)
    (F : G.Paths k → ℝ) (hf : Continuous F) :
    expect μ (fun w => Real.exp (-G.adjacent β w) * F (G.middle y b * w)) =
    expect μ (fun w => Real.exp (-G.adjacent β w) * F w) := by
  apply tendsto_nhds_unique (h.windows 1 1 (F := fun w =>
    Real.exp (-G.adjacent β w) * F (G.middle y b * w)) (by fun_prop))
  exact (h.windows 1 1 (F := fun w => Real.exp (-G.adjacent β w) * F w)
    (by fun_prop)).congr' (Eventually.of_forall fun n => (G.cut_middle hb n y b F).symm)

end YangMills.OS.SpatialGraph
