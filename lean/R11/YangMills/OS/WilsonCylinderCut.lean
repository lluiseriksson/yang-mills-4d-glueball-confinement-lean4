import YangMills.OS.WilsonCylinderTransfer

/-!
# The geometric time cut and the physical slice

The temporal links are integrated together. They act by the two vertex
gauges on the upper slice. An arbitrary continuous insertion gives the
Haar average over its gauge orbit. The normalized six-link Gibbs integral
is exactly a matrix element of the one-step transfer.
-/

noncomputable section
namespace YangMills.OS.WilsonCylinder
open MeasureTheory Slice
open scoped RealInnerProductSpace
variable {k : ℕ} [NeZero k]

/-- Pull back along the inverse action to average over a vertex orbit. -/
def average (f : C(Links k, ℝ)) : C(Links k, ℝ) :=
  step (linksHaar k) ⟨fun p => f (gaugeUpper p.2⁻¹ p.1), by unfold gaugeUpper; fun_prop⟩ 1

theorem average_apply (f : C(Links k, ℝ)) (x : Links k) :
    average f x = ∫ a, f (gaugeUpper a⁻¹ x) ∂linksHaar k := by
  simp [average, step_apply]

theorem average_invariant (f : C(Links k, ℝ)) : average f ∈ physical k := by
  intro b x
  rw [average_apply, average_apply,
    ← integral_mul_left_eq_self (fun a => f (gaugeUpper a⁻¹ (gaugeUpper b x))) b]
  apply integral_congr_ae
  filter_upwards [] with a
  congr 1
  ext <;> simp [gaugeUpper, mul_assoc]

def project (f : C(Links k, ℝ)) : physical k := ⟨average f, average_invariant f⟩

theorem average_fixed {f : C(Links k, ℝ)} (hf : f ∈ physical k) : average f = f := by
  have he : ∀ a x, f (gaugeUpper a x) = f x := hf
  ext x
  simp [average_apply, he]

/-- Fubini and the single simultaneous vertex change of variables. -/
theorem integrate_gauges (f g : C(Links k, ℝ)) :
    (∫ y, ∫ a, f (gaugeUpper a y) * g y ∂linksHaar k ∂linksHaar k) =
    ∫ y, f y * average g y ∂linksHaar k := by
  rw [integral_integral_swap (by
    apply test_integrable
    unfold Function.uncurry gaugeUpper
    fun_prop)]
  simp_rw [average_apply, ← integral_const_mul]
  rw [integral_integral_swap (μ := linksHaar k) (ν := linksHaar k)
    (f := fun y a => f y * g (gaugeUpper a⁻¹ y)) (by
      apply test_integrable
      unfold Function.uncurry gaugeUpper
      fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [← integral_gauge a (fun y => f y * g (gaugeUpper a⁻¹ y))]
  have he (y : Links k) : gaugeUpper a⁻¹ (gaugeUpper a y) = y := by
    ext <;> simp [gaugeUpper, mul_assoc]
  simp_rw [he]

theorem integrate_physical (f g : C(Links k, ℝ)) (hf : f ∈ physical k) :
    (∫ y, g y * f y ∂linksHaar k) = ∫ y, average g y * f y ∂linksHaar k := by
  have he : ∀ a y, f (gaugeUpper a y) = f y := hf
  simpa [he, mul_comm] using integrate_gauges f g

/-- Literal Wilson action on the six independent positive links. -/
def exponent (β : ℝ) (A : WilsonCylinder (Color k)) : ℝ :=
  β * (traceProbe k (face0 A) + traceProbe k (face1 A))

theorem exponent_wilson (β : ℝ) (A : WilsonCylinder (Color k)) :
    exponent β A = -β * @wilsonAction 2 2 (Color k) _ (geometry (Color k))
      (fun U => -traceProbe k U) (toGaugeConfig A) := by
  change _ = -β * ∑ p : Fin 2, -traceProbe k
    (@GaugeConfig.plaquetteHolonomy 2 2 (Color k) _ (geometry (Color k)) (toGaugeConfig A) p)
  rw [Fin.sum_univ_two, plaquetteHolonomy_zero, plaquetteHolonomy_one]
  unfold exponent
  ring

theorem density_weight (β : ℝ) (A : WilsonCylinder (Color k)) :
    Real.exp (exponent β A) = weight k β (A.1.1, gaugeUpper A.2 A.1.2) := by
  rw [weight_eq, exponent, face0_eq_relative_gaugeUpper, face1_eq_relative_gaugeUpper]

theorem density_continuous (k : ℕ) [NeZero k] (β : ℝ) :
    Continuous (fun A : WilsonCylinder (Color k) => Real.exp (exponent β A)) := by
  simp_rw [density_weight]
  unfold gaugeUpper
  fun_prop

abbrev base (k : ℕ) [NeZero k] := (linksHaar k |>.prod (linksHaar k)).prod (linksHaar k)

theorem cut_integral (K : Kernel (Links k)) (f g : C(Links k, ℝ)) :
    (∫ A, f A.1.1 * (K (A.1.1, gaugeUpper A.2 A.1.2) * g A.1.2) ∂base k) =
      pair (linksHaar k) f (average g) K := by
  let F : WilsonCylinder (Color k) → ℝ :=
    fun A => f A.1.1 * (K (A.1.1, gaugeUpper A.2 A.1.2) * g A.1.2)
  have hi : Integrable F (base k) := test_integrable (by unfold F gaugeUpper; fun_prop)
  change (∫ A, F A ∂base k) = _
  rw [integral_prod F hi, integral_prod _ hi.integral_prod_left, pair_step, inner_inc]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold F
  simp only [integral_const_mul, step_apply]
  exact congrArg (f x * ·) (integrate_gauges (K.curry x) g)

theorem partition_eq_mass (k : ℕ) [NeZero k] (β : ℝ) :
    (∫ A, Real.exp (exponent β A) ∂base k) = rowMass k β := by
  have h := cut_integral (weight k β) 1 1
  rw [average_fixed (one_physical k), pair_step, step_const _ _ _ (weight_row β),
    inner_inc] at h
  simp only [density_weight]
  simpa using h

/-- Wilson probability on the actual cylinder, before temporal gauge fixing. -/
def gibbs (k : ℕ) [NeZero k] (β : ℝ) : Measure (WilsonCylinder (Color k)) :=
  (base k).tilted (exponent β)

instance gibbs_probability (k : ℕ) [NeZero k] (β : ℝ) : IsProbabilityMeasure (gibbs k β) :=
  isProbabilityMeasure_tilted (test_integrable (density_continuous k β))

def sliceState (f : C(Links k, ℝ)) : Hilbert k :=
  state (linksHaar k) (physical k) (project f)

/-- Ordered lower/upper insertions. The upper insertion is exactly the
lower-slice observable composed with the oriented edge reflection. -/
theorem sun_cylinder_matrix_element (β : ℝ) (f g : C(Links k, ℝ)) :
    (∫ A, f A.1.1 * g (reflect A).1.1 ∂gibbs k β) =
      ⟪sliceState f, transfer k β (sliceState g)⟫ := by
  rw [gibbs, integral_tilted, partition_eq_mass]
  have he : (∫ A, (Real.exp (exponent β A) / rowMass k β) •
      (f A.1.1 * g (reflect A).1.1) ∂base k) =
      pair (linksHaar k) f (average g) (transition k β) := by
    rw [← cut_integral]
    apply integral_congr_ae
    filter_upwards [] with A
    rw [smul_eq_mul, transition_apply, density_weight]
    change _ * (f A.1.1 * g A.1.2) = _
    ring
  rw [he, sliceState, sliceState, transfer, (law k β).matrix_element,
    pair_step, pair_step, inner_inc, inner_inc]
  exact integrate_physical _ f ((law k β).stable (project g))

theorem sun_cylinder_reflection_positive {β : ℝ} (hb : 0 ≤ β) (f : C(Links k, ℝ)) :
    0 ≤ ∫ A, f A.1.1 * f (reflect A).1.1 ∂gibbs k β := by
  rw [sun_cylinder_matrix_element, real_inner_comm]
  have hp := (sun_cylinder_transfer_gap k hb).2.1
  rw [ContinuousLinearMap.isPositive_iff] at hp
  exact hp.2 (sliceState f)

end YangMills.OS.WilsonCylinder
