import YangMills.OS.SpatialGraph
import YangMills.OS.SlicePerron

/-!
# Wilson kernel on an arbitrary spatial graph

Both endpoints carry half the spatial action. The Gram kernel couples
corresponding edges. Integrating a temporal frame reinstates all crossing
plaquettes with a single shared temporal link at each vertex.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonCylinder WilsonSlab

variable (G : SpatialGraph) {k : ℕ} [NeZero k]

abbrev μ (k : ℕ) [NeZero k] := vertexHaar G.E k

scoped instance haarFull (k : ℕ) [NeZero k] : (G.μ k).IsOpenPosMeasure := by
  letI : Measure.IsHaarMeasure (sunHaarProb k) := by unfold sunHaarProb; infer_instance
  unfold μ vertexHaar
  infer_instance

abbrev Hilbert (k : ℕ) [NeZero k] := ↥(Space (G.μ k) (G.invariant k))

theorem gauge_integral (a : G.Frame k) (f : G.Links k → ℝ) :
    (∫ x, f (G.gauge a x) ∂G.μ k) = ∫ x, f x ∂G.μ k := by
  let l := a ∘ G.src
  let r := (a ∘ G.dst)⁻¹
  change (∫ x, f (l*x*r) ∂G.μ k) = _
  rw [integral_mul_left_eq_self (fun z => f (z*r)) l, integral_mul_right_eq_self]

def spatial (k : ℕ) (e : G.E) : C(G.Links k, Color k) := ⟨fun x => x e, continuous_apply e⟩

def potential (k : ℕ) [NeZero k] : C(G.Links k, ℝ) :=
  ∑ p, G.loopTrace k (G.word p)

theorem potential_apply (x : G.Links k) :
    G.potential k x = ∑ p, traceProbe k (G.hol x (G.word p)) := by
  simp [potential, ContinuousMap.sum_apply, loopTrace]

theorem potential_invariant (k : ℕ) [NeZero k] : G.potential k ∈ G.invariant k :=
  Submodule.sum_mem _ fun p _ => G.loop_invariant (G.closed p)

theorem potential_varies (h : G.HasFaceWitness) (hk : 2 ≤ k) :
    ∃ x, G.potential k x < G.potential k 1 := by
  obtain ⟨p,e,w,hw,he⟩ := h
  obtain ⟨x,hx⟩ := G.loop_lt hk e he
  refine ⟨x,?_⟩
  simp only [potential, ContinuousMap.sum_apply, G.loop_one]
  refine Finset.sum_lt_sum (fun i _ => le_of_abs_le (traceProbe_bound _))
    ⟨p,Finset.mem_univ _,?_⟩
  rwa [hw]

def faceLog (k : ℕ) [NeZero k] (β : ℝ) : C(G.Links k, ℝ) := β • G.potential k

def dressing (k : ℕ) [NeZero k] (β : ℝ) : C(G.Links k, ℝ) :=
  ⟨fun x => Real.exp (G.faceLog k (β/2) x), by fun_prop⟩

theorem dressing_pos (β : ℝ) (x : G.Links k) : 0 < G.dressing k β x := Real.exp_pos _

theorem dressing_sq (β : ℝ) (x : G.Links k) :
    G.dressing k β x ^ 2 = Real.exp (β * ∑ p, traceProbe k (G.hol x (G.word p))) := by
  simp only [sq, dressing, faceLog, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
    smul_eq_mul, ← Real.exp_add, G.potential_apply]
  congr 1
  ring

theorem dressing_invariant (k : ℕ) [NeZero k] (β : ℝ) :
    G.dressing k β ∈ G.invariant k := fun a x =>
  congrArg Real.exp (congrArg ((β/2) * ·) (G.potential_invariant k a x))

theorem dressing_varies (h : G.HasFaceWitness) (hk : 2 ≤ k) {β : ℝ} (hb : 0 < β) :
    ∃ x y, G.dressing k β x ≠ G.dressing k β y := by
  obtain ⟨x,hx⟩ := G.potential_varies h hk
  exact ⟨x,1,(Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx (half_pos hb))).ne⟩

def coordLink (i : G.E × Coord k) : C(G.Links k, ℝ) :=
  (entry i.2).comp (G.spatial k i.1)

theorem coord_separates (k : ℕ) :
    (Algebra.adjoin ℝ (Set.range (G.coordLink (k := k)))).SeparatesPoints := by
  intro x y h
  by_contra hn
  have e (i : G.E × Coord k) : G.coordLink i x = G.coordLink i y := by
    by_contra ne
    exact hn ⟨_, ⟨G.coordLink i,Algebra.subset_adjoin (Set.mem_range_self i),rfl⟩,ne⟩
  apply h
  funext l
  apply Subtype.ext
  ext i j
  apply Complex.ext
  · exact e (l,i,j,true)
  · exact e (l,i,j,false)

def kinetic (k : ℕ) [NeZero k] (β : ℝ) : Kernel (G.Links k) :=
  NormedSpace.exp (gram (β/k) G.coordLink)

theorem kinetic_eq (β : ℝ) (x y : G.Links k) :
    G.kinetic k β (x,y) = Real.exp (β * ∑ i, traceProbe k (x i * (y i)⁻¹)) := by
  rw [kinetic, exp_apply, gram_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change β / k * (∑ p, entry p (x i) * entry p (y i)) = _
  rw [entry_dot, div_mul_eq_mul_div, mul_div_assoc]
  rfl

theorem kinetic_row (β : ℝ) (x : G.Links k) :
    (∫ y, G.kinetic k β (x,y) ∂G.μ k) = ∫ y, G.kinetic k β (1,y) ∂G.μ k := by
  rw [← integral_mul_right_eq_self (fun y => G.kinetic k β (x,y)) x]
  simp [G.kinetic_eq]

/-- The temporal-gauge kernel before division by the Perron eigenvalue.
The frame identity below recovers the shared temporal links. -/
def wilson (k : ℕ) [NeZero k] (β : ℝ) : Kernel (G.Links k) :=
  G.kinetic k β * rankOne (G.dressing k β)

theorem wilson_eq (β : ℝ) (x y : G.Links k) :
    G.wilson k β (x,y) = Real.exp ((β/2)*G.potential k x +
      (β/2)*G.potential k y +
      β * ∑ i, traceProbe k (x i * (y i)⁻¹)) := by
  simp only [wilson, ContinuousMap.mul_apply, G.kinetic_eq, rankOne, dressing, faceLog,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, Real.exp_add]
  exact mul_comm _ _

theorem wilson_symm (k : ℕ) [NeZero k] (β : ℝ) : Symm (G.wilson k β) := by
  intro x y
  simp only [wilson, kinetic, ContinuousMap.mul_apply, rankOne, ContinuousMap.coe_mk,
    exp_apply, gram_apply]
  simp_rw [mul_comm (G.coordLink _ x), mul_comm (G.dressing k β x)]

theorem wilson_gauge (β : ℝ) (a : G.Frame k) (x y : G.Links k) :
    G.wilson k β (G.gauge a x,G.gauge a y) = G.wilson k β (x,y) := by
  have hc (a b x y : Color k) :
      traceProbe k (a*x*b⁻¹ * (a*y*b⁻¹)⁻¹) = traceProbe k (x*y⁻¹) := by
    rw [show a*x*b⁻¹ * (a*y*b⁻¹)⁻¹ = a * ((x*y⁻¹)*a⁻¹) by group, traceProbe_cyclic]
    simp
  simp only [wilson, ContinuousMap.mul_apply, rankOne, ContinuousMap.coe_mk,
    G.dressing_invariant k β a x, G.dressing_invariant k β a y, G.kinetic_eq]
  simp only [gauge, hc]

theorem wilson_stable (β : ℝ) (f : C(G.Links k, ℝ)) (hf : f ∈ G.invariant k) :
    step (G.μ k) (G.wilson k β) f ∈ G.invariant k := by
  intro a x
  rw [step_apply, step_apply,
    ← G.gauge_integral a (fun y => G.wilson k β (G.gauge a x,y) * f y)]
  have he : ∀ y, f (G.gauge a y) = f y := hf a
  simp_rw [G.wilson_gauge, he]

theorem probe_sum_bound {I : Type} [Fintype I] (f : I → Color k) :
    |∑ i, traceProbe k (f i)| ≤ (Fintype.card I : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun _ _ => traceProbe_bound _)).trans (by simp)

theorem kinetic_bounds (k : ℕ) [NeZero k] {β : ℝ} (hb : 0 ≤ β) :
    Bounds (G.kinetic k β) (Real.exp (-Fintype.card G.E * β))
      (Real.exp (Fintype.card G.E * β)) := by
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_self (by positivity)), ?_⟩
  rintro ⟨x,y⟩
  rw [G.kinetic_eq, Real.exp_le_exp, Real.exp_le_exp]
  obtain ⟨hl,hu⟩ := abs_le.mp (probe_sum_bound fun i => x i * (y i)⁻¹)
  constructor <;> nlinarith

theorem wilson_bounds (k : ℕ) [NeZero k] {β : ℝ} (hb : 0 ≤ β) :
    Bounds (G.wilson k β) (Real.exp (-((Fintype.card G.E : ℝ) + Fintype.card G.F)*β))
      (Real.exp (((Fintype.card G.E : ℝ) + Fintype.card G.F)*β)) := by
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_self (by positivity)), ?_⟩
  rintro ⟨x,y⟩
  rw [G.wilson_eq, Real.exp_le_exp, Real.exp_le_exp, G.potential_apply, G.potential_apply]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (probe_sum_bound fun p => G.hol x (G.word p))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (probe_sum_bound fun p => G.hol y (G.word p))
  obtain ⟨h₅,h₆⟩ := abs_le.mp (probe_sum_bound fun i => x i * (y i)⁻¹)
  constructor <;> nlinarith

def mass (k : ℕ) [NeZero k] (β : ℝ) (x : G.Links k) :=
  ∫ y, G.wilson k β (x,y) ∂G.μ k

/-- At a minimum of the dressing every integrand is bounded by the
min-max product times the kinetic weight, strictly on an open set. At a
maximum the reverse bound holds. Right Haar invariance equates the two
kinetic masses. -/
theorem mass_varies (h : G.HasFaceWitness) (hk : 2 ≤ k) {β : ℝ} (hb : 0 < β) :
    ∃ x y, G.mass k β x < G.mass k β y := by
  let D := G.dressing k β
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty D.continuous.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty D.continuous.continuousOn
  have lo (z : G.Links k) : D x ≤ D z := hx (Set.mem_univ z)
  have hi (z : G.Links k) : D z ≤ D y := hy (Set.mem_univ z)
  have hxy : D x < D y := by
    obtain ⟨p,q,hne⟩ := G.dressing_varies h hk hb
    by_contra! h
    exact hne (le_antisymm ((hi p).trans (h.trans (lo q))) ((hi q).trans (h.trans (lo p))))
  have hp (z w : G.Links k) : 0 < G.kinetic k β (z,w) := by
    rw [G.kinetic_eq]
    exact Real.exp_pos _
  let c := D x * D y
  have h₁ (z : G.Links k) : G.wilson k β (x,z) ≤ G.kinetic k β (x,z) * c :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi z) (G.dressing_pos β x).le)
      (hp x z).le
  have h₂ (z : G.Links k) : G.kinetic k β (y,z) * c ≤ G.wilson k β (y,z) := by
    change G.kinetic k β (y,z) * (D x * D y) ≤ G.kinetic k β (y,z) * (D y * D z)
    rw [mul_comm (D x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lo z)
      (G.dressing_pos β y).le) (hp y z).le
  have hs : G.wilson k β (x,x) < G.kinetic k β (x,x) * c :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hxy (G.dressing_pos β x)) (hp x x)
  have hc : Continuous (fun z => G.kinetic k β (x,z) * c - G.wilson k β (x,z)) := by fun_prop
  have lt := integral_pos_of_integrable_nonneg_nonzero (μ := G.μ k) (x := x)
    hc (test_integrable hc) (fun z => sub_nonneg.mpr (h₁ z)) (sub_pos.mpr hs).ne'
  rw [integral_sub (test_integrable (by fun_prop)) (test_integrable (by fun_prop)),
    integral_mul_const, G.kinetic_row] at lt
  have le := integral_mono (μ := G.μ k) (test_integrable (by fun_prop))
    (test_integrable (by fun_prop)) h₂
  rw [integral_mul_const, G.kinetic_row] at le
  exact ⟨x,y,(sub_pos.mp lt).trans_le le⟩

/-- The temporal frame restores all shared temporal links.
The spatial coefficients are β/2 on the two boundary slices. -/
theorem wilson_frame (β : ℝ) (x y : G.Links k) (a : G.Frame k) :
    Real.exp (logWeight G.src G.dst (G.spatial k) (G.faceLog k (β/2)) β ((x,y),a)) =
      G.wilson k β (x,G.gauge a y) := by
  have he : G.faceLog k (β/2) (G.gauge a y) = G.faceLog k (β/2) y :=
    Real.exp_injective (G.dressing_invariant k β a y)
  rw [G.wilson_eq]
  change _ = Real.exp (G.faceLog k (β/2) x + G.faceLog k (β/2) (G.gauge a y) +
    β * ∑ i, traceProbe k (x i * (G.gauge a y i)⁻¹))
  rw [he]
  simp [logWeight, square, spatial, gauge, mul_assoc]

theorem framed_step (β : ℝ) {f : C(G.Links k, ℝ)} (hf : f ∈ G.invariant k)
    (x : G.Links k) (a : G.Frame k) :
    (∫ y, Real.exp (logWeight G.src G.dst (G.spatial k) (G.faceLog k (β/2)) β ((x,y),a)) * f y ∂G.μ k)
      = step (G.μ k) (G.wilson k β) f x := by
  rw [step_apply, ← G.gauge_integral a (fun y => G.wilson k β (x,y) * f y)]
  have he : ∀ y, f (G.gauge a y) = f y := hf a
  simp_rw [G.wilson_frame, he]

end YangMills.OS.SpatialGraph
