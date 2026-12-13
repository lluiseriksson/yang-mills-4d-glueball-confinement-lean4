import YangMills.OS.WilsonLimitStates
import YangMills.OS.WilsonLimitWindows

/-!
# Windows of arbitrarily small propagation

Normalize disjoint continuous functions of the plaquette trace in Haar
L². Their Haar means go to zero by Bessel, while their OS norms stay
bounded below. This also distinguishes a translated window.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Filter Topology Windows
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

theorem small_means (hk : 2 ≤ k) :
    ∃ f : ℕ → C(Color k,ℝ), (∀ n, Central (f n)) ∧ (∀ n x, 0 ≤ f n x) ∧
      (∀ n, (∫ x, f n x ^ 2 ∂sunHaarProb k) = 1) ∧
      Tendsto (fun n => ∫ x, f n x ∂sunHaarProb k) atTop (𝓝 0) := by
  let ν := sunHaarProb k
  letI : ν.IsHaarMeasure := by unfold ν sunHaarProb; infer_instance
  let r (x : Color k) := ((k : ℝ)*traceProbe k x - (k-2 : ℝ))/2
  have hr : Continuous r := by
    have := traceProbe_continuous k
    unfold r
    fun_prop
  let t (n : ℕ) : C(Color k,ℝ) := ⟨fun x => tent n (r x),by unfold tent; fun_prop⟩
  have ht (n : ℕ) : ‖inc ν (t n)‖ ≠ 0 := by
    obtain ⟨s,hs,hs'⟩ := exists_between (cut_strict (Nat.lt_succ_self n))
    have hl : 0 ≤ Windows.cut n := by
      simpa [Windows.cut] using cut_strict.monotone (Nat.zero_le n)
    have hu : Windows.cut (n+1) ≤ 1 := sub_le_self _ (by positivity)
    obtain ⟨x,hx⟩ := trace_interval hk (t := s) ⟨hl.trans hs.le,hs'.le.trans hu⟩
    have hp : t n x ≠ 0 := by
      change tent n (r x) ≠ 0
      rw [show r x = s from hx]
      exact (lt_max_of_lt_right (lt_min (sub_pos.mpr hs) (sub_pos.mpr hs'))).ne'
    have h : 0 < ⟪inc ν (t n),inc ν (t n)⟫ := by
      rw [inner_inc]
      exact integral_pos_of_integrable_nonneg_nonzero (x := x)
        (by fun_prop) (test_integrable (by fun_prop)) (fun _ => mul_self_nonneg _) (mul_ne_zero hp hp)
    rw [real_inner_self_eq_norm_sq] at h
    exact fun e => by simp [e] at h
  let f (n : ℕ) := ‖inc ν (t n)‖⁻¹ • t n
  have ho : Orthonormal ℝ (fun i => inc ν (f i)) := by
    constructor
    · intro i
      change ‖inc ν (f i)‖ = 1
      unfold f
      rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (ht i)]
    · intro i j hij
      change ⟪inc ν (f i),inc ν (f j)⟫ = 0
      rw [inner_inc]
      have he (x) : f i x * f j x = 0 := by
        change (_ * tent i (r x)) * (_ * tent j (r x)) = (0 : ℝ)
        rw [mul_mul_mul_comm,tent_disjoint hij,mul_zero]
      simp_rw [he]
      exact integral_zero _ _
  refine ⟨f,fun n a g => ?_,fun n x => mul_nonneg (by positivity) (le_max_left _ _),
    fun n => ?_,?_⟩
  · have e : r (a*g*a⁻¹) = r g := by
      unfold r
      rw [traceProbe_cyclic,inv_mul_cancel_left]
    simp only [f,ContinuousMap.smul_apply,t,ContinuousMap.coe_mk,e]
  · have h : ⟪inc ν (f n),inc ν (f n)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq,ho.norm_eq_one n,one_pow]
    simpa only [inner_inc,sq] using h
  · have h := (ho.inner_products_summable (inc ν 1)).tendsto_atTop_zero
    have hs := h.sqrt
    simp only [inner_inc,ContinuousMap.one_apply,mul_one,Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_zero] at hs
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hs

namespace Reconstruction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (A : Reconstruction μ H) (L : Limit hb φ μ)

include L A in
theorem window (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C) :
    ∃ f : C(Color k,ℝ), Central f ∧ (∀ x, 0 ≤ f x) ∧
      C * (factor β * (∫ g, f g ∂sunHaarProb k) * mean μ (loop f)) <
        reflected μ (loop f) (loop f) 0 := by
  obtain ⟨f,hc,hp,hn,ht⟩ := small_means hk
  have hd := factor_pos β
  have hh := ((ht.const_mul (C * factor β)).pow 2).const_mul (factor β)
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  obtain ⟨i,hi⟩ := (hh.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨f i,hc i,hp i,?_⟩
  let v := A.j (loop (f i))
  have hl := L.haar (f i)
  rw [hn,← A.norm_sq] at hl
  have hm : mean μ (loop (f i)) ≤ ‖v‖ := by
    rw [← A.mean_eq]
    exact (real_inner_le_norm _ _).trans_eq (by rw [A.gap.vacuum.unit,one_mul])
  have ha : C * factor β * (∫ g, f i g ∂sunHaarProb k) < ‖v‖ := by
    by_contra! h
    exact hi.not_ge (hl.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h 2) hd.le))
  have hn' : 0 < ‖v‖ := lt_of_le_of_lt (mul_nonneg (mul_pos hC hd).le
    (integral_nonneg (hp i))) ha
  rw [← A.norm_sq,← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (mul_pos hC hd).le (integral_nonneg (hp i)))).trans_lt
    ((mul_lt_mul_of_pos_right ha hn').trans_eq (sq _).symm)

include L in
theorem moved (hk : 2 ≤ k) (a : Lattice 3) (ha : a ≠ 0) :
    ∃ f ∈ physical k, A.j (shiftTest a f) ≠ A.j f := by
  by_contra! h
  obtain ⟨f,hc,hp,hw⟩ := A.window L hk one_pos
  rw [one_mul] at hw
  have hn : a+a ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    intro he
    have H := congrFun he i
    simp only [Pi.add_apply,Pi.zero_apply] at H hi
    omega
  have hn' : Pi.single 1 1 + (a+a) ≠ 0 := by
    intro he
    have H := congrFun he 1
    simp only [Pi.add_apply,Pi.single_eq_same,Pi.zero_apply] at H
    omega
  have he : A.j (shiftTest (a+a) (loop f)) = A.j (loop f) := by
    have hh : shiftTest (a+a) (loop f) = shiftTest a (shiftTest a (loop f)) :=
      ContinuousMap.ext fun p => by simp [shiftTest,add_assoc]
    rw [hh,h _ (physical_shift a (loop_physical hc)),h _ (loop_physical hc)]
  have H := L.cross hn hn' f hp
  rw [← A.inner,← A.mean_eq,he,A.inner,A.mean_eq] at H
  exact hw.not_ge H

include L in
theorem small_step (hk : 2 ≤ k) (C : ℝ) :
    ∃ v : A.space, Real.exp C * ⟪v,A.transfer v⟫ < ‖v‖^2 := by
  obtain ⟨f,hc,hp,hw⟩ := A.window L hk (Real.exp_pos C)
  let t : physical k := ⟨loop f,loop_physical hc⟩
  refine ⟨A.state t,?_⟩
  have e := A.state_pair t t 1
  rw [pow_one] at e
  rw [e,show ‖A.state t‖^2 = _ from A.norm_sq t.val]
  exact (mul_le_mul_of_nonneg_left (L.step f hp hc) (Real.exp_pos _).le).trans_lt hw

end Reconstruction
end YangMills.OS.SpatialGraph.Thermo
