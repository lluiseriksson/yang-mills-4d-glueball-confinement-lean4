import YangMills.OS.WilsonSlab
import YangMills.OS.SlicePerron

/-!
# The open square as a 2+1 dimensional Wilson time slice

The four links and vertex gauges use the orientation of WilsonSlab.Cube.
The kernel has four temporal squares and half of each spatial plaquette.
-/

noncomputable section
namespace YangMills.OS.WilsonSlab.Cube
open MeasureTheory Slice WilsonCylinder
open scoped RealInnerProductSpace
variable {k : ℕ} [NeZero k]

abbrev μ (k : ℕ) [NeZero k] := vertexHaar (Fin 4) k

scoped instance haarFull (k : ℕ) [NeZero k] : (μ k).IsOpenPosMeasure := by
  letI : Measure.IsHaarMeasure (sunHaarProb k) := by unfold sunHaarProb; infer_instance
  unfold μ vertexHaar
  infer_instance

def gauge (a x : SliceLinks k) : SliceLinks k :=
  fun i => a (src i) * x i * (a (dst i))⁻¹

theorem gauge_integral (a : SliceLinks k) (f : SliceLinks k → ℝ) :
    (∫ x, f (gauge a x) ∂μ k) = ∫ x, f x ∂μ k := by
  let l := a ∘ src
  let r := (a ∘ dst)⁻¹
  change (∫ x, f (l*x*r) ∂μ k) = _
  rw [integral_mul_left_eq_self (fun z => f (z*r)) l, integral_mul_right_eq_self]

def invariant (k : ℕ) : Submodule ℝ C(SliceLinks k, ℝ) where
  carrier := {f | ∀ a x, f (gauge a x) = f x}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg a x
    exact congrArg₂ (· + ·) (hf a x) (hg a x)
  smul_mem' := by
    intro c f hf a x
    exact congrArg (c • ·) (hf a x)

theorem invariant_closed (k : ℕ) : IsClosed (invariant k : Set C(SliceLinks k, ℝ)) := by
  change IsClosed {f : C(SliceLinks k, ℝ) | ∀ a x, f (gauge a x) = f x}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun x =>
    isClosed_eq (continuous_eval_const _) (continuous_eval_const _)

theorem invariant_one (k : ℕ) : (1 : C(SliceLinks k, ℝ)) ∈ invariant k := fun _ _ => rfl

abbrev Hilbert (k : ℕ) [NeZero k] := ↥(Space (μ k) (invariant k))

def dressing (k : ℕ) [NeZero k] (β : ℝ) : C(SliceLinks k, ℝ) :=
  ⟨fun x => Real.exp (faceLog k (β/2) x), by fun_prop⟩

theorem dressing_pos (β : ℝ) (x : SliceLinks k) : 0 < dressing k β x := Real.exp_pos _

theorem dressing_sq (β : ℝ) (x : SliceLinks k) :
    dressing k β x ^ 2 = Real.exp (β * traceProbe k (WilsonSquare.holonomy x)) := by
  simp only [sq, dressing, faceLog, ContinuousMap.coe_mk, ← Real.exp_add]
  congr 1
  ring

theorem dressing_invariant (k : ℕ) [NeZero k] (β : ℝ) :
    dressing k β ∈ invariant k := by
  intro a x
  have he : WilsonSquare.holonomy (gauge a x) =
      a 0 * (WilsonSquare.holonomy x * (a 0)⁻¹) := by
    change a 0 * x 0 * (a 1)⁻¹ * (a 1 * x 1 * (a 2)⁻¹) *
      (a 3 * x 2 * (a 2)⁻¹)⁻¹ * (a 0 * x 3 * (a 3)⁻¹)⁻¹ = _
    unfold WilsonSquare.holonomy
    group
  simp only [dressing, faceLog, ContinuousMap.coe_mk, he]
  rw [traceProbe_cyclic]
  simp

theorem dressing_varies (hk : 2 ≤ k) {β : ℝ} (hb : 0 < β) :
    ∃ x y, dressing k β x ≠ dressing k β y := by
  by_contra! h
  have eq (g : Color k) : fundamentalObservable k g = k := by
    have e := h ![g,1,1,1] ![1,1,1,1]
    simp [dressing, faceLog, WilsonSquare.holonomy, traceProbe] at e
    have hn : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    exact (div_left_inj' hn).mp (e.resolve_right hb.ne') |>.trans
      (sunHaarProb_trace_re_nontrivial k)
  have he := fundamentalObservable_mean_zero k hk
  simp_rw [eq] at he
  exact (NeZero.ne k) (by simpa using he)

def coordLink (i : Fin 4 × Coord k) : C(SliceLinks k, ℝ) :=
  (entry i.2).comp (spatial k i.1)

theorem coord_separates (k : ℕ) :
    (Algebra.adjoin ℝ (Set.range (coordLink (k := k)))).SeparatesPoints := by
  intro x y h
  by_contra hn
  have e (i : Fin 4 × Coord k) : coordLink i x = coordLink i y := by
    by_contra ne
    exact hn ⟨_, ⟨coordLink i,Algebra.subset_adjoin (Set.mem_range_self i),rfl⟩,ne⟩
  apply h
  funext l
  apply Subtype.ext
  ext i j
  apply Complex.ext
  · exact e (l,i,j,true)
  · exact e (l,i,j,false)

def kinetic (k : ℕ) [NeZero k] (β : ℝ) : Kernel (SliceLinks k) :=
  NormedSpace.exp (gram (β/k) coordLink)

theorem kinetic_eq (β : ℝ) (x y : SliceLinks k) :
    kinetic k β (x,y) = Real.exp (β * ∑ i, traceProbe k (x i * (y i)⁻¹)) := by
  rw [kinetic, exp_apply, gram_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change β / k * (∑ p, entry p (x i) * entry p (y i)) = _
  rw [entry_dot, div_mul_eq_mul_div, mul_div_assoc]
  rfl

theorem kinetic_row (β : ℝ) (x : SliceLinks k) :
    (∫ y, kinetic k β (x,y) ∂μ k) = ∫ y, kinetic k β (1,y) ∂μ k := by
  rw [← integral_mul_right_eq_self (fun y => kinetic k β (x,y)) x]
  simp [kinetic_eq]

/-- The temporal-gauge kernel before division by the Perron eigenvalue.
The frame identity below recovers the shared temporal links. -/
def wilson (k : ℕ) [NeZero k] (β : ℝ) : Kernel (SliceLinks k) :=
  kinetic k β * rankOne (dressing k β)

theorem wilson_eq (β : ℝ) (x y : SliceLinks k) :
    wilson k β (x,y) = Real.exp ((β/2)*traceProbe k (WilsonSquare.holonomy x) +
      (β/2)*traceProbe k (WilsonSquare.holonomy y) +
      β * ∑ i, traceProbe k (x i * (y i)⁻¹)) := by
  simp only [wilson, ContinuousMap.mul_apply, kinetic_eq, rankOne, dressing, faceLog,
    ContinuousMap.coe_mk, Real.exp_add]
  exact mul_comm _ _

theorem wilson_symm (k : ℕ) [NeZero k] (β : ℝ) : Symm (wilson k β) := by
  intro x y
  simp only [wilson, kinetic, ContinuousMap.mul_apply, rankOne, ContinuousMap.coe_mk,
    exp_apply, gram_apply]
  simp_rw [mul_comm (coordLink _ x), mul_comm (dressing k β x)]

theorem wilson_gauge (β : ℝ) (a x y : SliceLinks k) :
    wilson k β (gauge a x,gauge a y) = wilson k β (x,y) := by
  have hc (a b x y : Color k) :
      traceProbe k (a*x*b⁻¹ * (a*y*b⁻¹)⁻¹) = traceProbe k (x*y⁻¹) := by
    rw [show a*x*b⁻¹ * (a*y*b⁻¹)⁻¹ = a * ((x*y⁻¹)*a⁻¹) by group, traceProbe_cyclic]
    simp
  simp only [wilson, ContinuousMap.mul_apply, rankOne, ContinuousMap.coe_mk,
    dressing_invariant k β a x, dressing_invariant k β a y, kinetic_eq]
  simp only [gauge, hc]

theorem wilson_stable (β : ℝ) (f : C(SliceLinks k, ℝ)) (hf : f ∈ invariant k) :
    step (μ k) (wilson k β) f ∈ invariant k := by
  intro a x
  rw [step_apply, step_apply,
    ← gauge_integral a (fun y => wilson k β (gauge a x,y) * f y)]
  have he : ∀ y, f (gauge a y) = f y := hf a
  simp_rw [wilson_gauge, he]

theorem sum_probe_bound (x y : SliceLinks k) :
    |∑ i, traceProbe k (x i * (y i)⁻¹)| ≤ 4 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun i _ => traceProbe_bound _)).trans (by simp)

theorem kinetic_bounds (k : ℕ) [NeZero k] {β : ℝ} (hb : 0 ≤ β) :
    Bounds (kinetic k β) (Real.exp (-4*β)) (Real.exp (4*β)) := by
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith), ?_⟩
  rintro ⟨x,y⟩
  rw [kinetic_eq, Real.exp_le_exp, Real.exp_le_exp]
  obtain ⟨hl,hu⟩ := abs_le.mp (sum_probe_bound x y)
  constructor <;> nlinarith

theorem wilson_bounds (k : ℕ) [NeZero k] {β : ℝ} (hb : 0 ≤ β) :
    Bounds (wilson k β) (Real.exp (-5*β)) (Real.exp (5*β)) := by
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith), ?_⟩
  rintro ⟨x,y⟩
  rw [wilson_eq, Real.exp_le_exp, Real.exp_le_exp]
  have hi := sum_probe_bound x y
  obtain ⟨h₁,h₂⟩ := abs_le.mp (traceProbe_bound (WilsonSquare.holonomy x))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (traceProbe_bound (WilsonSquare.holonomy y))
  obtain ⟨h₅,h₆⟩ := abs_le.mp hi
  constructor <;> nlinarith

def mass (k : ℕ) [NeZero k] (β : ℝ) (x : SliceLinks k) :=
  ∫ y, wilson k β (x,y) ∂μ k

/-- At a minimum of the dressing every integrand is bounded by the
min-max product times the kinetic weight, strictly on an open set. At a
maximum the reverse bound holds. Right Haar invariance equates the two
kinetic masses. -/
theorem sun_square_mass_varies (hk : 2 ≤ k) {β : ℝ} (hb : 0 < β) :
    ∃ x y, mass k β x < mass k β y := by
  let D := dressing k β
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty D.continuous.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty D.continuous.continuousOn
  have lo (z : SliceLinks k) : D x ≤ D z := hx (Set.mem_univ z)
  have hi (z : SliceLinks k) : D z ≤ D y := hy (Set.mem_univ z)
  have hxy : D x < D y := by
    obtain ⟨p,q,hne⟩ := dressing_varies hk hb
    by_contra! h
    exact hne (le_antisymm ((hi p).trans (h.trans (lo q))) ((hi q).trans (h.trans (lo p))))
  have hp (z w : SliceLinks k) : 0 < kinetic k β (z,w) := by
    rw [kinetic_eq]
    exact Real.exp_pos _
  let c := D x * D y
  have h₁ (z : SliceLinks k) : wilson k β (x,z) ≤ kinetic k β (x,z) * c :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi z) (dressing_pos β x).le)
      (hp x z).le
  have h₂ (z : SliceLinks k) : kinetic k β (y,z) * c ≤ wilson k β (y,z) := by
    change kinetic k β (y,z) * (D x * D y) ≤ kinetic k β (y,z) * (D y * D z)
    rw [mul_comm (D x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lo z)
      (dressing_pos β y).le) (hp y z).le
  have hs : wilson k β (x,x) < kinetic k β (x,x) * c :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hxy (dressing_pos β x)) (hp x x)
  have hc : Continuous (fun z => kinetic k β (x,z) * c - wilson k β (x,z)) := by fun_prop
  have lt := integral_pos_of_integrable_nonneg_nonzero (μ := μ k) (x := x)
    hc (test_integrable hc) (fun z => sub_nonneg.mpr (h₁ z)) (sub_pos.mpr hs).ne'
  rw [integral_sub (test_integrable (by fun_prop)) (test_integrable (by fun_prop)),
    integral_mul_const, kinetic_row] at lt
  have le := integral_mono (μ := μ k) (test_integrable (by fun_prop))
    (test_integrable (by fun_prop)) h₂
  rw [integral_mul_const, kinetic_row] at le
  exact ⟨x,y,(sub_pos.mp lt).trans_le le⟩

/-- The temporal frame restores all four shared temporal links.
The spatial coefficients are β/2 on the two boundary slices. -/
theorem wilson_frame (β : ℝ) (x y a : SliceLinks k) :
    Real.exp (logWeight src dst (spatial k) (faceLog k (β/2)) β ((x,y),a)) =
      wilson k β (x,gauge a y) := by
  have he : faceLog k (β/2) (gauge a y) = faceLog k (β/2) y :=
    Real.exp_injective (dressing_invariant k β a y)
  rw [wilson_eq]
  change _ = Real.exp (faceLog k (β/2) x + faceLog k (β/2) (gauge a y) +
    β * ∑ i, traceProbe k (x i * (gauge a y i)⁻¹))
  rw [he]
  simp [logWeight, square, spatial, gauge, mul_assoc]

theorem framed_step (β : ℝ) {f : C(SliceLinks k, ℝ)} (hf : f ∈ invariant k)
    (x a : SliceLinks k) :
    (∫ y, Real.exp (logWeight src dst (spatial k) (faceLog k (β/2)) β ((x,y),a)) * f y ∂μ k)
      = step (μ k) (wilson k β) f x := by
  rw [step_apply, ← gauge_integral a (fun y => wilson k β (x,y) * f y)]
  have he : ∀ y, f (gauge a y) = f y := hf a
  simp_rw [wilson_frame, he]

end YangMills.OS.WilsonSlab.Cube
