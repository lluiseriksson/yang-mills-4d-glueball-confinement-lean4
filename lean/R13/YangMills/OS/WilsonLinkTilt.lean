import YangMills.OS.WilsonCenterCuts

/-!
# Removing the six plaquettes through a link

Specialize the DLR change of variables to one parallel-link twist.
All terms except the three forward and three backward plaquettes can
be absorbed into the test. The resulting tilted mean vanishes in every
nontrivial eigencharacter of this twist.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo.Center

open MeasureTheory TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

def transverse (i : Axis) := univ.erase i

@[simp] theorem mem_transverse {i d : Axis} : d ∈ transverse i ↔ d ≠ i := by
  simp [transverse]

@[simp] theorem card_transverse (i : Axis) : (transverse i).card = 3 := by
  rw [transverse,card_erase_of_mem (mem_univ i)]
  decide

variable {k : ℕ} [NeZero k]

def incidentAction (i : Axis) (z : Point) (w : Config k) : ℝ :=
  ∑ d ∈ transverse i, (faceScore w z i d + faceScore w (z - basis d) i d)

@[fun_prop] theorem continuous_incident (i : Axis) (z : Point) :
    Continuous (incidentAction (k := k) i z) := by
  unfold incidentAction
  apply continuous_finset_sum
  intro d hd
  simp_rw [square_score _ _ i d (mem_transverse.mp hd)]
  fun_prop

theorem incident_bound (i : Axis) (z : Point) (w : Config k) :
    |incidentAction i z w| ≤ 6 := by
  have h (x : Point) (d : Axis) : |faceScore w x i d| ≤ 1 := by
    unfold faceScore
    split
    · norm_num
    · exact traceProbe_bound _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun d (_ : d ∈ transverse i) => (abs_add_le _ _).trans
      (add_le_add (h z d) (h (z - basis d) d)))).trans_eq ?_)
  norm_num

private theorem sum_axis (i : Axis) (f : Axis → ℝ) :
    ∑ d, f d = f i + ∑ d ∈ transverse i, f d :=
  (add_sum_erase _ _ (mem_univ _)).symm

private theorem action_diff {i : Axis} {v w : Config k}
    (heq : ∀ x d, d ≠ i → linkAt v x d = linkAt w x d) (y : Point) :
    action y v - action y w =
      ∑ d ∈ transverse i, (faceScore v y i d - faceScore w y i d) := by
  let f (a b : Axis) := faceScore v y a b - faceScore w y a b
  have he (a b : Axis) (ha : a ≠ i) (hb : b ≠ i) : f a b = 0 := by
    simp [f,faceScore,fun x => heq x a ha,fun x => heq x b hb]
  have hr (a : Axis) (ha : a ∈ transverse i) : (∑ b, f a b) = f i a := by
    rw [sum_axis i,sum_eq_zero (fun b hb => he a b (mem_transverse.mp ha) (mem_transverse.mp hb)),
      add_zero]
    simp only [f,faceScore_symm _ y a i]
  have hz : f i i = 0 := by simp [f,faceScore]
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [mul_sub,twice_action,twice_action,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  change ∑ a, ∑ b, f a b = 2 * ∑ d ∈ transverse i, f i d
  rw [sum_axis i,sum_congr rfl hr,sum_axis i,hz,zero_add,two_mul]

private theorem face_diff_sum {i d : Axis} (hd : d ≠ i) {z : Point} {v w : Config k}
    (heq : ∀ x j, x ≠ z ∨ j ≠ i → linkAt v x j = linkAt w x j) :
    let f := fun y => faceScore v y i d - faceScore w y i d
    ∑ y ∈ roots z, f y = f z + f (z - basis d) := by
  intro f
  have hn : z ≠ z - basis d := by
    intro e
    exact basis_ne_zero d (by simpa using (sub_eq_self.mp e.symm))
  have hs : ({z,z - basis d} : Finset Point) ⊆ roots z := by
    have hz : z ∈ roots z := mem_image.mpr ⟨0,zero_step,sub_zero _⟩
    have hd' : basis d ∈ steps := by rw [steps_axis]; simp
    exact insert_subset hz (singleton_subset_iff.mpr (mem_image_of_mem (fun u => z-u) hd'))
  rw [← sum_subset hs (f := f) (by
    intro y _ hy
    simp only [mem_insert,mem_singleton,not_or] at hy
    have hn' : y + basis d ≠ z := mt eq_sub_iff_add_eq.mpr hy.2
    simp [f,faceScore,heq y i (.inl hy.1),heq (y + basis d) i (.inl hn'),
      fun x => heq x d (.inr hd)]),
    sum_pair hn]

/-- Removing the six incident faces makes the local energy independent
of the selected link, for arbitrary replacements of that link. -/
theorem incident_change_of_agree {i : Axis} {z : Point} {v w : Config k}
    (heq : ∀ x j, x ≠ z ∨ j ≠ i → linkAt v x j = linkAt w x j) :
    energy (roots z) v - incidentAction i z v =
      energy (roots z) w - incidentAction i z w := by
  suffices energy (roots z) v - energy (roots z) w =
      incidentAction i z v - incidentAction i z w by linarith
  rw [energy,energy,← sum_sub_distrib]
  simp_rw [action_diff (i := i) (v := v) (w := w) (fun x d hd => heq x d (.inr hd))]
  rw [sum_comm,incidentAction,incidentAction,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [face_diff_sum (mem_transverse.mp hd) heq]
  ring

theorem incident_change (i : Axis) (z : Point) (w : Config k) :
    let v := twist i {z} * w
    energy (roots z) v - incidentAction i z v =
      energy (roots z) w - incidentAction i z w := by
  apply incident_change_of_agree
  rintro x j (hx|hj)
  · simp [link_twist,hit,hx]
  · simp [link_twist,hit,hj]

variable {β : ℝ} {μ : ProbabilityMeasure (Config k)}

theorem incident_tilt (h : LocalLaw β μ) (i : Axis) (z : Point)
    {F : Config k → ℝ} (hf : Continuous F) :
    expect μ (fun w => Real.exp (-(β * incidentAction i z w)) * F (twist i {z} * w)) =
    expect μ (fun w => Real.exp (-(β * incidentAction i z w)) * F w) := by
  let D (w : Config k) := energy (roots z) w - incidentAction i z w
  have inv (w : Config k) : D (twist i {z} * w) = D w := incident_change i z w
  have eq (w : Config k) (t : ℝ) :
      Real.exp (-(β * energy (roots z) w)) * (Real.exp (β * D w) * t) =
        Real.exp (-(β * incidentAction i z w)) * t := by
    rw [← mul_assoc,← Real.exp_add]
    unfold D
    ring_nf
  have H := h z (generator k i) (fun w => Real.exp (β * D w) * F w) (by unfold D; fun_prop)
  simp only [← twist_singleton,inv,eq] at H
  exact H

def tilt (β : ℝ) (i : Axis) (z : Point) (w : Config k) : ℂ :=
  ↑(-(β * incidentAction i z w))

@[fun_prop] theorem continuous_tilt (β : ℝ) (i : Axis) (z : Point) :
    Continuous (tilt (k := k) β i z) := by unfold tilt; fun_prop

theorem tilt_zero (h : LocalLaw β μ) {i : Axis} {z : Point} {F : Config k → ℂ}
    (hf : Continuous F) {c : ℂ} (hc : c ≠ 1) (he : ∀ w, F (twist i {z} * w) = c * F w) :
    meanℂ μ (fun w => Complex.exp (tilt β i z w) * F w) = 0 := by
  let D (w : Config k) := Complex.exp (tilt β i z w)
  have heq : meanℂ μ (fun w => D w * F (twist i {z} * w)) =
      meanℂ μ (fun w => D w * F w) := by
    apply Complex.ext
    · rw [meanℂ_re μ (by unfold D; fun_prop),meanℂ_re μ (by unfold D; fun_prop)]
      simp only [D,tilt,← Complex.ofReal_exp,Complex.re_ofReal_mul]
      exact incident_tilt h i z (F := fun w => (F w).re) (by fun_prop)
    · rw [meanℂ_im μ (by unfold D; fun_prop),meanℂ_im μ (by unfold D; fun_prop)]
      simp only [D,tilt,← Complex.ofReal_exp,Complex.im_ofReal_mul]
      exact incident_tilt h i z (F := fun w => (F w).im) (by fun_prop)
  simp only [meanℂ,he,mul_left_comm (D _) c] at heq
  exact (mul_eq_zero.mp (show (c - 1) * meanℂ μ (fun w => D w * F w) = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]
    exact (integral_const_mul (μ := (μ : Measure _)) c (fun w => D w * F w)).symm.trans heq)).resolve_left (sub_ne_zero.mpr hc)

end YangMills.OS.SpatialGraph.Thermo.Center
