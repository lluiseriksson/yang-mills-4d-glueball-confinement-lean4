import YangMills.OS.SliceGram
import YangMills.OS.WilsonHaarGap
import YangMills.OS.PhysicalWilsonCylinderMeasure

/-!
# SU(k) transfer on a two-link spatial circle

In temporal gauge the two timelike plaquettes have relative holonomies
x₀ y₀⁻¹ and x₁ y₁⁻¹. Their joint Wilson factor has constant row mass.
The transfer acts on the entire real L² closure of the continuous functions
invariant under both vertex gauges. No character truncation is made.
-/

noncomputable section
namespace YangMills.OS.WilsonCylinder
open MeasureTheory Slice
open scoped RealInnerProductSpace

variable {k : ℕ} [NeZero k]

abbrev Links (k : ℕ) := Color k × Color k

abbrev linksHaar (k : ℕ) [NeZero k] : Measure (Links k) :=
  (sunHaarProb k).prod (sunHaarProb k)

theorem integral_gauge (a : Links k) (f : Links k → ℝ) :
    (∫ x, f (gaugeUpper a x) ∂linksHaar k) = ∫ x, f x ∂linksHaar k := by
  change (∫ x, f (a * x * a.swap⁻¹) ∂linksHaar k) = _
  rw [integral_mul_left_eq_self (fun z => f (z * a.swap⁻¹)) a,
    integral_mul_right_eq_self]

def physical (k : ℕ) : Submodule ℝ C(Links k, ℝ) where
  carrier := {f | ∀ a x, f (gaugeUpper a x) = f x}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg a x
    exact congrArg₂ (· + ·) (hf a x) (hg a x)
  smul_mem' := by
    intro c f hf a x
    exact congrArg (c • ·) (hf a x)

theorem one_physical (k : ℕ) : (1 : C(Links k, ℝ)) ∈ physical k := fun _ _ => rfl

abbrev Hilbert (k : ℕ) [NeZero k] := ↥(Space (linksHaar k) (physical k))

def vacuum (k : ℕ) [NeZero k] : Hilbert k :=
  state (linksHaar k) (physical k) ⟨1,one_physical k⟩

abbrev Coord (k : ℕ) := Fin k × Fin k × Bool

def entry (p : Coord k) : C(Color k, ℝ) where
  toFun x := if p.2.2 then (x.val p.1 p.2.1).re else (x.val p.1 p.2.1).im
  continuous_toFun := by
    have h : Continuous (fun x : Color k => x.val p.1 p.2.1) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
    split
    · exact Complex.continuous_re.comp h
    · exact Complex.continuous_im.comp h

theorem entry_dot (x y : Color k) :
    (∑ p : Coord k, entry p x * entry p y) = fundamentalObservable k (x * y⁻¹) := by
  change _ = (Matrix.trace (x.val * (star y : Color k).val)).re
  simp only [Matrix.trace, Matrix.diag, Matrix.specialUnitaryGroup.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Complex.re_sum, Fintype.sum_prod_type, Fintype.sum_bool, entry,
    ContinuousMap.coe_mk, Bool.false_eq_true, if_true, if_false, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

abbrev Index (k : ℕ) := Coord k ⊕ Coord k

def feature : Index k → C(Links k, ℝ) :=
  Sum.elim (fun p => (entry p).comp ⟨Prod.fst, continuous_fst⟩)
    (fun p => (entry p).comp ⟨Prod.snd, continuous_snd⟩)

def weight (k : ℕ) [NeZero k] (β : ℝ) : Kernel (Links k) :=
  NormedSpace.exp (gram (β/k) feature)

theorem weight_eq (β : ℝ) (x y : Links k) :
    weight k β (x,y) = Real.exp (β *
      (traceProbe k (x.1 * y.1⁻¹) + traceProbe k (x.2 * y.2⁻¹))) := by
  rw [weight, exp_apply, gram_apply, Fintype.sum_sum_type]
  change Real.exp (β / k * ((∑ p, entry p x.1 * entry p y.1) +
    ∑ p, entry p x.2 * entry p y.2)) = _
  rw [entry_dot, entry_dot]
  unfold traceProbe
  congr 1
  ring

theorem weight_symm (β : ℝ) : Symm (weight k β) := by
  intro x y
  simp only [weight, exp_apply, gram_apply]
  simp_rw [mul_comm (feature _ x)]

theorem weight_gauge (β : ℝ) (a x y : Links k) :
    weight k β (gaugeUpper a x, gaugeUpper a y) = weight k β (x,y) := by
  have hc (a b x y : Color k) :
      traceProbe k (a*x*b⁻¹ * (a*y*b⁻¹)⁻¹) = traceProbe k (x*y⁻¹) := by
    rw [show a*x*b⁻¹ * (a*y*b⁻¹)⁻¹ = a * ((x*y⁻¹)*a⁻¹) by group,
      traceProbe_cyclic]
    simp
  rw [weight_eq, weight_eq]
  simp only [gaugeUpper, hc]

def rowMass (k : ℕ) [NeZero k] (β : ℝ) : ℝ :=
  ∫ y, weight k β (1,y) ∂linksHaar k

theorem mass_pos (k : ℕ) [NeZero k] (β : ℝ) : 0 < rowMass k β := by
  unfold rowMass
  simp_rw [weight_eq]
  apply integral_exp_pos
  simp_rw [← weight_eq]
  exact test_integrable (by fun_prop)

theorem weight_row (β : ℝ) (x : Links k) :
    (∫ y, weight k β (x,y) ∂linksHaar k) = rowMass k β := by
  rw [← integral_mul_right_eq_self (fun y => weight k β (x,y)) x]
  unfold rowMass
  simp [weight_eq]

def transition (k : ℕ) [NeZero k] (β : ℝ) : Kernel (Links k) :=
  (rowMass k β)⁻¹ • weight k β

theorem transition_apply (β : ℝ) (x y : Links k) :
    transition k β (x,y) = weight k β (x,y) / rowMass k β := by
  simp [transition, div_eq_inv_mul]

theorem law (k : ℕ) [NeZero k] (β : ℝ) : Law (linksHaar k) (physical k) (transition k β) where
  symm x y := by rw [transition_apply, transition_apply, weight_symm β x y]
  nonneg := by
    rintro ⟨x,y⟩
    rw [transition_apply, weight_eq]
    exact div_nonneg (Real.exp_pos _).le (mass_pos k β).le
  row x := by
    simp_rw [transition_apply]
    rw [integral_div, weight_row, div_self (mass_pos k β).ne']
  stable := by
    intro f a x
    rw [step_apply, step_apply,
      ← integral_gauge a (fun y => transition k β (gaugeUpper a x,y) * f.val y)]
    have hf : ∀ y, f.val (gaugeUpper a y) = f.val y := f.property a
    simp_rw [transition_apply, weight_gauge, hf]

abbrev transfer (k : ℕ) [NeZero k] (β : ℝ) : Hilbert k →L[ℝ] Hilbert k :=
  (law k β).transfer

theorem weight_bounds {β : ℝ} (hb : 0 ≤ β) (x y : Links k) :
    Real.exp (-2*β) ≤ weight k β (x,y) ∧ weight k β (x,y) ≤ Real.exp (2*β) := by
  rw [weight_eq, Real.exp_le_exp, Real.exp_le_exp]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (traceProbe_bound (x.1 * y.1⁻¹))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (traceProbe_bound (x.2 * y.2⁻¹))
  constructor <;> nlinarith

theorem transition_lower {β : ℝ} (hb : 0 ≤ β) (p : Links k × Links k) :
    Real.exp (-4*β) ≤ transition k β p := by
  have hm : rowMass k β ≤ Real.exp (2*β) := by
    have hu := integral_mono (μ := linksHaar k) (test_integrable (by fun_prop))
      (integrable_const _) (fun y => (weight_bounds hb (1 : Links k) y).2)
    simpa [rowMass] using hu
  rw [transition_apply, le_div_iff₀ (mass_pos k β)]
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show -4*β + 2*β = -2*β by ring]
  exact (weight_bounds hb _ _).1

/-- One step, including positivity and the operator norm on all physical
fluctuations. No infinite volume assertion is involved. -/
theorem sun_cylinder_transfer_gap (k : ℕ) [NeZero k] {β : ℝ} (hb : 0 ≤ β) :
    VacuumTransfer (transfer k β) (vacuum k) ∧ (transfer k β).IsPositive ∧
    ‖projectedTransfer (transfer k β) (vacuum k)‖ ≤ 1 - Real.exp (-4*β) ∧
    1 - Real.exp (-4*β) < 1 := by
  refine ⟨(law k β).vacuum (one_physical k), (law k β).positive (one_physical k) ?_,
    (law k β).gap (one_physical k) (by rw [Real.exp_le_one_iff]; linarith)
      (transition_lower hb), sub_lt_self _ (Real.exp_pos _)⟩
  intro f
  rw [transition, map_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (mass_pos k β).le)
    (pair_exp_nonneg _ feature (div_nonneg hb (by positivity)) f.val)

end YangMills.OS.WilsonCylinder
