import YangMills.OS.WilsonAverages

/-!
# A finite positive expansion for connections through time

An active interaction joins all sites of its support. Reaching time n
requires at least n distinct active interactions when each spans at most
one time step. Erasing the last interaction pays for that step without
counting paths or using independence of Wilson plaquettes.
-/

noncomputable section
namespace YangMills.OS.TemporalClusters
open Finset
open scoped Classical

variable {X A : Type} (s : A → Finset X) (t : X → ℕ)

inductive Reach (B : Finset A) : X → Prop
  | start {x} : t x = 0 → Reach B x
  | step {x y a} : a ∈ B → x ∈ s a → y ∈ s a → Reach B y → Reach B x

/-- Either a connection avoids a specified interaction or it reaches
a site of that interaction without first using it. -/
theorem avoid {B : Finset A} {x : X} (h : Reach s t B x) (a : A) :
    Reach s t (B.erase a) x ∨ ∃ y ∈ s a, Reach s t (B.erase a) y := by
  induction h with
  | start hx => exact .inl (.start hx)
  | @step x y b hb hx hy _ ih =>
    rcases ih with h | h
    · by_cases he : b = a
      · subst b
        exact .inr ⟨y,hy,h⟩
      exact .inl (.step (mem_erase.mpr ⟨he,hb⟩) hx hy h)
    · exact .inr h

theorem peel {B : Finset A} {x : X} (h : Reach s t B x) (ht : 0 < t x) :
    ∃ a ∈ B, x ∈ s a ∧ ∃ y ∈ s a, Reach s t (B.erase a) y := by
  cases h with
  | start hx => exact (ht.ne' hx).elim
  | @step _ y a ha hx hy h =>
    refine ⟨a,ha,hx,?_⟩
    exact (avoid s t h a).elim (fun h => ⟨y,hy,h⟩) id

variable [Fintype A]

def incident (x : X) := univ.filter fun a => x ∈ s a

def charge (u : A → ℝ) (x : X) (B : Finset A) :=
  if Reach s t B x then ∏ a ∈ B, u a else 0

variable {u : A → ℝ} {δ D : ℝ}

omit [Fintype A] in
theorem charge_nonneg (hu : ∀ a, 0 ≤ u a) (x : X) (B : Finset A) :
    0 ≤ charge s t u x B := by
  unfold charge
  split
  · exact prod_nonneg fun a _ => hu a
  · exact le_rfl

theorem erase_sum (a : A) (f : Finset A → ℝ) (hf : ∀ B, 0 ≤ f B) :
    (∑ B : Finset A, if a ∈ B then f (B.erase a) else 0) ≤ ∑ B, f B := by
  let S := univ.filter fun B : Finset A => a ∈ B
  have hi : Set.InjOn (fun B : Finset A => B.erase a) S := by
    intro B hB C hC he
    have e := congrArg (insert a) he
    simpa only [insert_erase (mem_filter.mp hB).2,insert_erase (mem_filter.mp hC).2] using e
  rw [← sum_filter,← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun B _ _ => hf B

theorem charge_step (hu : ∀ a, 0 ≤ u a) (hb : ∀ a, u a ≤ δ) (hd : 0 ≤ δ)
    {x : X} (hx : 0 < t x) :
    (∑ B, charge s t u x B) ≤
      ∑ a ∈ incident s x, ∑ y ∈ s a, δ * ∑ B, charge s t u y B := by
  let f (a : A) (y : X) (B : Finset A) := if a ∈ B then δ * charge s t u y (B.erase a) else 0
  have hp (a y B) : 0 ≤ f a y B := by
    unfold f
    split
    · exact mul_nonneg hd (charge_nonneg s t hu _ _)
    · exact le_rfl
  calc
    _ ≤ ∑ B, ∑ a ∈ incident s x, ∑ y ∈ s a, f a y B := by
      refine sum_le_sum fun B _ => ?_
      unfold charge
      split
      next h =>
        obtain ⟨a,ha,hax,y,hay,hy⟩ := peel s t h hx
        have hi : a ∈ incident s x := mem_filter.mpr ⟨mem_univ _,hax⟩
        refine le_trans ?_ (single_le_sum (f := fun b => ∑ z ∈ s b, f b z B)
          (fun b _ => sum_nonneg fun z _ => hp b z B) hi)
        refine le_trans ?_ (single_le_sum (f := fun z => f a z B) (fun z _ => hp a z B) hay)
        change _ ≤ f a y B
        rw [show f a y B = δ * ∏ b ∈ B.erase a, u b by simp [f,ha,charge,hy],
          ← mul_prod_erase B u ha]
        exact mul_le_mul_of_nonneg_right (hb _) (prod_nonneg fun b _ => hu b)
      next => exact sum_nonneg fun a _ => sum_nonneg fun y _ => hp a y B
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [mul_sum]
      exact erase_sum a (fun B => δ * charge s t u y B)
        (fun B => mul_nonneg hd (charge_nonneg s t hu y B))

theorem connection_bound (hstep : ∀ a, ∀ x ∈ s a, ∀ y ∈ s a, t x ≤ t y + 1)
    (hdeg : ∀ x, (∑ a ∈ incident s x, ((s a).card : ℝ)) ≤ D) (hD : 0 ≤ D)
    (hu : ∀ a, 0 ≤ u a) (hb : ∀ a, u a ≤ δ) (hd : 0 ≤ δ)
    (n : ℕ) (x : X) (hx : n ≤ t x) :
    (∑ B, charge s t u x B) ≤ (D * δ)^n * ∏ a, (1 + u a) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_mul,prod_one_add,powerset_univ]
    refine sum_le_sum fun B _ => ?_
    unfold charge
    split
    · exact le_rfl
    · exact prod_nonneg fun a _ => hu a
  | succ n ih =>
    let Z := ∏ a, (1 + u a)
    have hz : 0 ≤ Z := prod_nonneg fun a _ => add_nonneg zero_le_one (hu a)
    refine (charge_step s t hu hb hd (show 0 < t x by omega)).trans ?_
    calc
      _ ≤ ∑ a ∈ incident s x, ∑ _y ∈ s a, δ * ((D * δ)^n * Z) := by
        refine sum_le_sum fun a ha => sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
          (ih y ?_) hd
        have := hstep a x (mem_filter.mp ha).2 y hy
        omega
      _ = (∑ a ∈ incident s x, ((s a).card : ℝ)) * (δ * ((D * δ)^n * Z)) := by
        simp only [sum_const,nsmul_eq_mul,sum_mul]
      _ ≤ D * (δ * ((D * δ)^n * Z)) := mul_le_mul_of_nonneg_right (hdeg x) (by positivity)
      _ = _ := by rw [pow_succ]; unfold Z; ring

open MeasureTheory Slice

-- The name of the integral lemma for finite sums varies across Mathlib versions.
private theorem integral_sum_tests {Y I : Type} [MeasurableSpace Y]
    {μ : Measure Y} (B : Finset I) {g : I → Y → ℝ} (h : ∀ i ∈ B, Integrable (g i) μ) :
    (∫ x, ∑ i ∈ B, g i x ∂μ) = ∑ i ∈ B, ∫ x, g i x ∂μ := by
  suffices Integrable (fun x => ∑ i ∈ B, g i x) μ ∧
      (∫ x, ∑ i ∈ B, g i x ∂μ) = ∑ i ∈ B, ∫ x, g i x ∂μ from this.2
  induction B using Finset.cons_induction_on with
  | empty => simp
  | cons i B hi ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨hb,he⟩ := ih h.2
    simp only [Finset.sum_cons]
    exact ⟨h.1.add hb, (integral_add h.1 hb).trans (congrArg (_ + ·) he)⟩

/-- After cancellation of disconnected terms the pointwise connection
estimate applies inside the integral. The boundary weight can be arbitrary. -/
theorem integral_bound {Y E : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Fintype E] (μ : Measure Y) [IsProbabilityMeasure μ]
    (hstep : ∀ a, ∀ x ∈ s a, ∀ y ∈ s a, t x ≤ t y + 1)
    (hdeg : ∀ x, (∑ a ∈ incident s x, ((s a).card : ℝ)) ≤ D) (hD : 0 ≤ D)
    {n : ℕ} (last : E → X) (hlast : ∀ e, n ≤ t (last e))
    (w F : Y → ℝ) (u : A → Y → ℝ)
    (hw : Continuous w) (hF : Continuous F) (hu : ∀ a, Continuous (u a))
    (hw0 : ∀ p, 0 ≤ w p) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |F p| ≤ C)
    (hd : 0 ≤ δ) (hr : ∀ a p, 0 ≤ u a p ∧ u a p ≤ δ)
    (cancel : ∀ B, (∀ e, ¬ Reach s t B (last e)) →
      (∫ p, w p * (∏ a ∈ B, u a p) * F p ∂μ) = 0) :
    |∫ p, w p * (∏ a, (1 + u a p)) * F p ∂μ| ≤
      C * Fintype.card E * (D * δ)^n * ∫ p, w p * (∏ a, (1 + u a p)) ∂μ := by
  let term (B : Finset A) (p : Y) := w p * (∏ a ∈ B, u a p) * F p
  let keep (B : Finset A) := ∃ e, Reach s t B (last e)
  let g (B : Finset A) (p : Y) := if keep B then term B p else 0
  have ct (B : Finset A) : Continuous (term B) := by unfold term; fun_prop
  have cg (B : Finset A) : Continuous (g B) := by
    unfold g
    by_cases h : keep B
    · simpa only [if_pos h] using ct B
    · simp only [if_neg h]; exact continuous_const
  have ei (B : Finset A) : (∫ p, term B p ∂μ) = ∫ p, g B p ∂μ := by
    by_cases h : keep B
    · simp [g,h]
    · simp only [g,if_neg h,integral_zero]
      exact cancel B (not_exists.mp h)
  have he (p : Y) : w p * (∏ a, (1 + u a p)) * F p = ∑ B, term B p := by
    rw [prod_one_add,powerset_univ,mul_sum,sum_mul]
  simp_rw [he]
  rw [integral_sum_tests _ (fun B _ => test_integrable (ct B))]
  simp_rw [ei]
  rw [← integral_sum_tests _ (fun B _ => test_integrable (cg B)),← integral_const_mul]
  have hnorm := norm_integral_le_integral_norm (μ := μ) (fun p => ∑ B, g B p)
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans (integral_mono
    (test_integrable (by fun_prop)) (test_integrable (by fun_prop)) ?_)
  intro p
  let v (a : A) := u a p
  have hv (a : A) : 0 ≤ v a := (hr a p).1
  have hB (B : Finset A) :
      |g B p| ≤ C * w p * ∑ e, charge s t v (last e) B := by
    have hc := mul_nonneg hC (hw0 p)
    by_cases h : keep B
    · obtain ⟨e,he⟩ := h
      rw [show g B p = term B p from if_pos ⟨e,he⟩]
      have hsum := single_le_sum (f := fun i => charge s t v (last i) B)
        (fun i _ => charge_nonneg s t hv _ B) (mem_univ e)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hc)
      have hn : 0 ≤ ∏ a ∈ B, u a p := prod_nonneg fun a _ => hv a
      simp only [term,abs_mul,abs_of_nonneg (hw0 p),abs_of_nonneg hn,charge,if_pos he,v]
      rw [mul_assoc C, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb p) (mul_nonneg (hw0 p) hn)
    · rw [show g B p = 0 from if_neg h,abs_zero]
      exact mul_nonneg hc (sum_nonneg fun _ _ => charge_nonneg s t hv _ B)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun B _ => hB B)).trans ?_)
  rw [← mul_sum,sum_comm]
  have hsum := sum_le_sum (s := (univ : Finset E)) fun e _ =>
    connection_bound s t hstep hdeg hD hv (fun a => (hr a p).2) hd n (last e) (hlast e)
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (hw0 p))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold v
  exact le_of_eq (by ring)

end YangMills.OS.TemporalClusters
