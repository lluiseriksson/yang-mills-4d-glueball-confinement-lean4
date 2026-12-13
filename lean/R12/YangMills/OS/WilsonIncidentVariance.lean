import YangMills.OS.WilsonPlaquetteMean
import YangMills.OS.WilsonLimitPlaquette

/-!
# Comparing the six incident faces with Haar measure

Each plaquette at a time link contains its own opposite time link.
Average those six links one at a time. The comparison costs at most
exp(12β) per link and does not assume independence under the DLR law.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo.Center
open MeasureTheory Slice TwoSided
open Finset hiding expect
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

private def changeTime (z : Point) (g : Color k) (w : Config k) := pin z (1,g) * w

omit [NeZero k] in
private theorem change_link (z : Point) (g : Color k) (w : Config k) (x : Point) (j : Axis) :
    linkAt (changeTime z g w) x j =
      (if x = z ∧ j = none then g else 1) * linkAt w x j := by
  unfold changeTime linkAt
  rw [read_mul,read_pin]
  cases j <;> by_cases hx : x = z <;> simp [hx,component]

/-- Uniform comparison for left translation on a single time link. -/
private theorem compare_time (h : LocalLaw β μ) (hb : 0 < β) (z : Point) (g : Color k)
    {F : Config k → ℝ} (hf : Continuous F) (hn : ∀ w, 0 ≤ F w) :
    Real.exp (-12*β) * TwoSided.expect μ (fun w => F (changeTime z g w)) ≤ TwoSided.expect μ F := by
  let E := energy (k := k) (roots z)
  have he (w : Config k) : -12 ≤ E (changeTime z g w) - E w := by
    have e := incident_change_of_agree (i := none) (z := z) (v := changeTime z g w) (w := w)
      (by rintro x j (hx|hj) <;> simp [change_link, *])
    unfold E
    linarith only [e,(abs_le.mp (incident_bound none z w)).2,
      (abs_le.mp (incident_bound none z (changeTime z g w))).1]
  have H := h z (1,g) (fun w => Real.exp (β * E w) * F w) (by unfold E; fun_prop)
  have one (w : Config k) :
      Real.exp (-(β * E w)) * (Real.exp (β * E w) * F w) = F w := by
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  change TwoSided.expect μ (fun w => Real.exp (-(β * E w)) *
    (Real.exp (β * E (changeTime z g w)) * F (changeTime z g w))) =
    TwoSided.expect μ (fun w => Real.exp (-(β * E w)) * (Real.exp (β * E w) * F w)) at H
  simp only [one] at H
  rw [← H,TwoSided.expect,TwoSided.expect,← integral_const_mul]
  apply integral_mono (test_integrable (by unfold changeTime; fun_prop))
    (test_integrable (by unfold E changeTime; fun_prop))
  intro w
  dsimp only
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left (he w) hb.le])) (hn _)

private abbrev Face := Fin 3 × Bool

/-- False denotes the face based one step behind the central link. -/
private def opposite (a : Face) : Point :=
  if a.2 then basis (some a.1) else -basis (some a.1)

private theorem opp_ne (a : Face) : opposite a ≠ 0 := by
  unfold opposite
  split <;> simp [basis_ne_zero]

private theorem opp_inj : Function.Injective opposite := by
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have he := congrArg (fun z => coordAt z (some i)) e
  have hn (z : Point) (j : Fin 3) : coordAt (-z) (some j) = -coordAt z (some j) := rfl
  by_cases h : i = j <;> cases u <;> cases v <;>
    simp [opposite,hn,coord_basis,h] at he ⊢

/-- Orient the face and choose the cyclic start so its opposite time
link occurs first and positively. -/
private def around (a : Face) (w : Config k) : Color k :=
  let d := some a.1
  let z := opposite a
  linkAt w z none * (if a.2 then
    (linkAt w (basis none) d)⁻¹ * (linkAt w 0 none)⁻¹ * linkAt w 0 d
    else linkAt w (z + basis none) d * (linkAt w 0 none)⁻¹ * (linkAt w z d)⁻¹)

@[fun_prop] private theorem continuous_around (a : Face) : Continuous (around (k := k) a) := by
  unfold around
  dsimp only
  split <;> fun_prop

omit [NeZero k] in
private theorem around_change (a b : Face) (g : Color k) (w : Config k) :
    around b (changeTime (opposite a) g w) = (if b = a then g else 1) * around b w := by
  simp [around,change_link,(opp_ne a).symm,opp_inj.eq_iff,mul_assoc]

private def faceSum (s : Finset Face) (w : Config k) :=
  ∑ a ∈ s, traceProbe k (around a w)

@[fun_prop] private theorem continuous_faceSum (s : Finset Face) :
    Continuous (faceSum (k := k) s) := by
  unfold faceSum
  exact continuous_finset_sum _ (fun a _ => (traceProbe_continuous k).comp (continuous_around a))

private theorem faceSum_all (w : Config k) : faceSum univ w = incidentAction none 0 w := by
  have e : transverse none = univ.image (@some (Fin 3)) := by ext a; cases a <;> simp
  rw [faceSum,Fintype.sum_prod_type,incidentAction,e,sum_image (Option.some_injective _).injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,faceScore_symm w 0 none (some i)]
  simp only [around,opposite,faceScore,reduceCtorEq,↓reduceIte,zero_add,zero_sub,
    neg_add_cancel,mul_assoc]
  rw [traceProbe_cyclic (linkAt w 0 (some i)),mul_assoc,mul_assoc]

private theorem face_average (hk : 2 ≤ k) {s : Finset Face} {a : Face} (ha : a ∉ s)
    (w : Config k) :
    (∫ g, faceSum (Insert.insert a s) (changeTime (opposite a) g w) ^ 2 ∂sunHaarProb k) =
      traceVariance k + faceSum s w ^ 2 := by
  have e (g : Color k) : faceSum (Insert.insert a s) (changeTime (opposite a) g w) =
      traceProbe k (g * around a w) - -faceSum s w := by
    rw [faceSum,sum_insert ha,around_change,if_pos rfl,sub_neg_eq_add,faceSum]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [around_change,if_neg (show b ≠ a by rintro rfl; contradiction),one_mul]
  have hm : (∫ g, traceProbe k g ∂sunHaarProb k) = 0 := by
    unfold traceProbe
    rw [integral_div,fundamentalObservable_mean_zero k hk,zero_div]
  simp_rw [e]
  rw [integral_mul_right_eq_self (fun g => (traceProbe k g - -faceSum s w)^2) (around a w),
    centered_square _ _ (traceProbe_continuous k),hm,mul_zero,sub_zero,neg_sq]
  rfl

private theorem faceSum_lower (h : LocalLaw β μ) (hk : 2 ≤ k) (hb : 0 < β) (s : Finset Face) :
    Real.exp (-12*β) ^ s.card * (s.card * traceVariance k) ≤
      TwoSided.expect μ (fun w => faceSum s w ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [faceSum,TwoSided.expect]
  | @insert a s ha ih =>
    let F (g : Color k) (w : Config k) := faceSum (Insert.insert a s) (changeTime (opposite a) g w) ^ 2
    have hc : Continuous (fun p : Color k × Config k => F p.1 p.2) := by
      unfold F changeTime
      fun_prop
    have hl := integral_mono (μ := sunHaarProb k)
      (test_integrable ((continuous_average (μ : Measure _) (f := F) hc).const_mul
        (Real.exp (-12*β)))) (integrable_const _) (fun g =>
          compare_time h hb (opposite a) g (F := fun w => faceSum (Insert.insert a s) w ^ 2)
            (by fun_prop) (fun _ => sq_nonneg _))
    rw [integral_const_mul,swap_average _ _ F hc,integral_const,probReal_univ,one_smul] at hl
    unfold F at hl
    simp_rw [face_average hk ha] at hl
    rw [integral_add (integrable_const _) (test_integrable (by fun_prop)),
      integral_const,probReal_univ,one_smul] at hl
    refine le_trans ?_ hl
    rw [card_insert_of_notMem ha,pow_succ',Nat.cast_add,Nat.cast_one,mul_assoc,
      add_mul,one_mul,mul_add,add_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (traceVariance_pos k).le (pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith)))) ih) (Real.exp_pos _).le

theorem incident_secondMoment (h : LocalLaw β μ) (hk : 2 ≤ k) (hb : 0 < β) :
    Real.exp (-72*β) * (6 * traceVariance k) ≤
      TwoSided.expect μ (fun w => incidentAction none 0 w ^ 2) := by
  have hl := faceSum_lower h hk hb univ
  rw [show (univ : Finset Face).card = 6 by decide,← Real.exp_nat_mul] at hl
  simpa only [Nat.cast_ofNat,show (6:ℝ) * (-12*β) = -72*β by ring,faceSum_all] using hl

end YangMills.OS.SpatialGraph.Thermo.Center
