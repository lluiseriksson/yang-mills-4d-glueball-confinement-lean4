import YangMills.OS.SliceKernel

/-!
# A positive eigenfunction by normalized powers

For a continuous kernel between a and b, with a positive, successive powers
on 1 have ratios in nested intervals. Each step contracts the width by
1 - a/b. Normalizing at a point gives uniform convergence, also inside
any closed invariant test space containing the constants.
-/

noncomputable section
namespace YangMills.OS.Slice
open MeasureTheory Topology Filter
open scoped RealInnerProductSpace
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {K : Kernel X} {a b : ℝ}

structure Bounds (K : Kernel X) (a b : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ b
  range : ∀ p, a ≤ K p ∧ K p ≤ b

variable (B : Bounds K a b)
include B

theorem Bounds.estimate (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (x : X) :
    a * (∫ y, f y ∂μ) ≤ step μ K f x ∧ step μ K f x ≤ b * (∫ y, f y ∂μ) := by
  rw [step_apply, ← integral_const_mul, ← integral_const_mul]
  constructor
  · exact integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop))
      fun y => mul_le_mul_of_nonneg_right (B.range _).1 (hf y)
  · exact integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop))
      fun y => mul_le_mul_of_nonneg_right (B.range _).2 (hf y)

variable [μ.IsOpenPosMeasure]

omit B in
theorem mean_pos (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) : 0 < ∫ y, f y ∂μ := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  exact integral_pos_of_integrable_nonneg_nonzero f.continuous (test_integrable f.continuous)
    (fun y => (hf y).le) (hf x).ne'

theorem Bounds.step_pos (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) (x : X) :
    0 < step μ K f x :=
  (mul_pos B.pos (mean_pos μ f hf)).trans_le (B.estimate μ f (fun y => (hf y).le) x).1

/-- Each new endpoint moves a fraction a/b towards the same ratio of
integrals. This comparison uses positivity of f - l g and u g - f. -/
theorem Bounds.narrow (f g : C(X, ℝ)) (hg : ∀ x, 0 < g x) {l u : ℝ}
    (h : ∀ x, l * g x ≤ f x ∧ f x ≤ u * g x) :
    ∃ l' u' : ℝ, l ≤ l' ∧ u' - l' = (u - l) * (1 - a/b) ∧
      ∀ x, l' * step μ K g x ≤ step μ K f x ∧ step μ K f x ≤ u' * step μ K g x := by
  let m := (∫ y, f y ∂μ) / ∫ y, g y ∂μ
  have hb := B.pos.trans_le B.le
  have hm := mean_pos μ g hg
  have he : m * (∫ y, g y ∂μ) = ∫ y, f y ∂μ := div_mul_cancel₀ _ hm.ne'
  have hl : l ≤ m := by
    apply (le_div_iff₀ hm).mpr
    rw [← integral_const_mul]
    exact integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop))
      fun x => (h x).1
  have hu : m ≤ u := by
    apply (div_le_iff₀ hm).mpr
    rw [← integral_const_mul]
    exact integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop))
      fun x => (h x).2
  have ha := B.pos
  refine ⟨l + (m-l)*(a/b), u - (u-m)*(a/b), le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hl) (by positivity)), by ring, fun x => ?_⟩
  have aux (c : ℝ) (hc : 0 ≤ c) :
      c * (a/b) * step μ K g x ≤ a * (c * ∫ y, g y ∂μ) := by
    refine (mul_le_mul_of_nonneg_left (B.estimate μ g (fun y => (hg y).le) x).2
      (by positivity : 0 ≤ c * (a/b))).trans_eq ?_
    field_simp
  have lo := (B.estimate μ (f - l • g) (fun y => sub_nonneg.mpr (h y).1) x).1
  have hi := (B.estimate μ (u • g - f) (fun y => sub_nonneg.mpr (h y).2) x).1
  simp only [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at lo hi
  rw [integral_sub (test_integrable (by fun_prop)) (test_integrable (by fun_prop)),
    integral_const_mul, ← he] at lo hi
  constructor
  · linarith only [lo, aux (m-l) (sub_nonneg.mpr hl)]
  · linarith only [hi, aux (u-m) (sub_nonneg.mpr hu)]

def power (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X) : ℕ → C(X, ℝ)
  | 0 => 1
  | n+1 => step μ K (power μ K n)

theorem Bounds.power_pos (n : ℕ) (x : X) : 0 < power μ K n x := by
  induction n generalizing x with
  | zero => exact one_pos
  | succ n ih => exact B.step_pos μ _ ih x

theorem Bounds.ratios (n : ℕ) :
    ∃ l u : ℝ, a ≤ l ∧ u-l = (b-a) * (1-a/b)^n ∧
      ∀ x, l * power μ K n x ≤ power μ K (n+1) x ∧
        power μ K (n+1) x ≤ u * power μ K n x := by
  induction n with
  | zero =>
    refine ⟨a,b,le_rfl,by simp,fun x => ?_⟩
    simpa [power] using B.estimate μ 1 (fun _ => le_of_lt one_pos) x
  | succ n ih =>
    obtain ⟨l,u,hl,he,h⟩ := ih
    obtain ⟨p,q,hp,eq,h'⟩ := B.narrow μ _ _ (B.power_pos μ n) h
    exact ⟨p,q,hl.trans hp,by rw [eq, he, pow_succ, mul_assoc],h'⟩

def anchored (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X) (o : X) (n : ℕ) :=
  (power μ K n o)⁻¹ • power μ K n

omit B [μ.IsOpenPosMeasure] in
theorem anchored_apply (K : Kernel X) (o x : X) (n : ℕ) :
    anchored μ K o n x = power μ K n x / power μ K n o := by
  simp [anchored, div_eq_inv_mul]

theorem Bounds.anchored_range (o x : X) (n : ℕ) :
    a/b ≤ anchored μ K o n x ∧ anchored μ K o n x ≤ b/a := by
  have ha := B.pos
  have hb := ha.trans_le B.le
  rw [anchored_apply]
  cases n with
  | zero =>
    simp only [power, ContinuousMap.one_apply, div_one]
    exact ⟨(div_le_one hb).mpr B.le, (one_le_div ha).mpr B.le⟩
  | succ n =>
    have est := B.estimate μ (power μ K n) (fun y => (B.power_pos μ n y).le)
    rw [div_le_div_iff₀ hb (B.power_pos μ _ _), div_le_div_iff₀ (B.power_pos μ _ _) ha]
    simp only [power]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left (est o).2 ha.le,
        mul_le_mul_of_nonneg_right (est x).1 hb.le]
    · nlinarith only [mul_le_mul_of_nonneg_right (est x).2 ha.le,
        mul_le_mul_of_nonneg_left (est o).1 hb.le]

theorem Bounds.cauchy (o : X) : CauchySeq (anchored μ K o) := by
  have ha := B.pos
  have hb := ha.trans_le B.le
  have hr : 0 ≤ 1 - a/b := sub_nonneg.mpr ((div_le_one hb).mpr B.le)
  have hd := sub_nonneg.mpr B.le
  refine cauchySeq_of_le_geometric (1-a/b) ((b/a)/a * (b-a))
    (sub_lt_self _ (by positivity)) fun n => (ContinuousMap.dist_le (by positivity)).mpr ?_
  intro x
  obtain ⟨l,u,hl,he,h⟩ := B.ratios μ n
  let r (z : X) := power μ K (n+1) z / power μ K n z
  have h' (z : X) : l ≤ r z ∧ r z ≤ u :=
    ⟨(le_div_iff₀ (B.power_pos μ n z)).mpr (h z).1,
      (div_le_iff₀ (B.power_pos μ n z)).mpr (h z).2⟩
  have ho : a ≤ r o := hl.trans (h' o).1
  have hp := B.power_pos μ n x
  have hq := B.power_pos μ n o
  have hs := B.power_pos μ (n+1) o
  have eq : anchored μ K o n x - anchored μ K o (n+1) x =
      anchored μ K o n x / r o * (r o - r x) := by
    simp only [anchored_apply, r]
    field_simp
  have hz : 0 ≤ anchored μ K o n x := by rw [anchored_apply]; positivity
  rw [Real.dist_eq, eq, abs_mul, abs_of_nonneg (div_nonneg hz (ha.le.trans ho)), mul_assoc, ← he]
  exact mul_le_mul (div_le_div₀ (by positivity) (B.anchored_range μ o x n).2 ha ho)
    (abs_le.mpr ⟨by linarith [(h' o).1,(h' x).2], by linarith [(h' x).1,(h' o).2]⟩)
    (abs_nonneg _) (by positivity)

/-- The eigenvalue normalizes the entire kernel by a single scalar. -/
theorem Bounds.perron (o : X) (M : Submodule ℝ C(X, ℝ)) (hc : IsClosed (M : Set C(X, ℝ)))
    (h1 : (1 : C(X, ℝ)) ∈ M) (hs : ∀ f ∈ M, step μ K f ∈ M) :
    ∃ (h : C(X, ℝ)) (r : ℝ), h ∈ M ∧ (∀ x, 0 < h x) ∧ 0 < r ∧
      ‖inc μ h‖ = 1 ∧ step μ K h = r • h := by
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (B.cauchy μ o)
  have hm : g ∈ M := by
    refine hc.mem_of_tendsto hg (Eventually.of_forall fun n => M.smul_mem _ ?_)
    change power μ K n ∈ M
    induction n with
    | zero => exact h1
    | succ n ih => exact hs _ ih
  have gp (x : X) : 0 < g x := by
    have ha := B.pos
    have hb := ha.trans_le B.le
    refine lt_of_lt_of_le (by positivity : 0 < a/b) ?_
    exact ge_of_tendsto (((continuous_eval_const x).tendsto g).comp hg)
      (Eventually.of_forall fun n => (B.anchored_range μ o x n).1)
  have ht (x : X) : Tendsto (fun n => step μ K (anchored μ K o n) x) atTop
      (𝓝 (step μ K g x)) :=
    tendsto_const_nhds.inner (𝕜 := ℝ) (((inc μ).continuous.tendsto g).comp hg)
  have he : step μ K g = step μ K g o • g := by
    ext x
    have hx : Tendsto (fun n => anchored μ K o (n+1) x) atTop (𝓝 (g x)) :=
      ((continuous_eval_const x).tendsto g).comp (hg.comp (tendsto_add_atTop_nat 1))
    refine tendsto_nhds_unique (ht x) (((ht o).mul hx).congr' (Eventually.of_forall ?_))
    intro n
    have hp := B.power_pos μ (n+1) o
    simp only [anchored, map_smul, ContinuousMap.smul_apply, smul_eq_mul, power]
    rw [power] at hp
    field_simp
  have hn : 0 < ‖inc μ g‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have eq := ContinuousMap.toLp_injective μ (𝕜 := ℝ) (hz.trans (map_zero (inc μ)).symm)
    exact (gp o).ne' (congrArg (fun f : C(X, ℝ) => f o) eq)
  refine ⟨‖inc μ g‖⁻¹ • g, step μ K g o, M.smul_mem _ hm,
    fun x => mul_pos (inv_pos.mpr hn) (gp x), B.step_pos μ g gp o, ?_, ?_⟩
  · rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  · rw [map_smul]
    exact (congrArg (‖inc μ g‖⁻¹ • ·) he).trans (smul_comm _ _ _)

end YangMills.OS.Slice
