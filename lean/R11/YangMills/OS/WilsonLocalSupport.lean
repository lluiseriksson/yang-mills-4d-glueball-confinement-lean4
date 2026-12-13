import YangMills.OS.WilsonInfiniteLattice

/-!
# A uniform one-link comparison for the vacuum slice

Changing one link affects only incident scores. This gives a volume-free
ratio bound for the Perron function, hence a Haar lower bound for a loop
which traverses that link only once.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice Finset
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} [DecidableEq G.E]

theorem local_kernel (hb : 0 ≤ β) {e : G.E} (hl : G.load e ≤ 49)
    {x y : G.Links k} (h : ∀ i, i ≠ e → x i = y i) (z : G.Links k) :
    G.wilson k β (x,z) ≤ Real.exp (98*β) * G.wilson k β (y,z) := by
  let c (a : G.E ⊕ G.F) : ℕ := if e ∈ G.scope a then (G.scope a).card else 0
  have he (a : G.E ⊕ G.F) : G.score x z a - G.score y z a ≤ 2 * c a := by
    by_cases ha : e ∈ G.scope a
    · have h₁ : 1 ≤ (c a : ℝ) := by
        exact_mod_cast (show 1 ≤ c a by
          unfold c
          rw [if_pos ha]
          exact card_pos.mpr ⟨e,ha⟩)
      linarith [(abs_le.mp (G.score_bound x z a)).2,(abs_le.mp (G.score_bound y z a)).1]
    · have heq : G.score x z a = G.score y z a := by
        cases a with
        | inl i =>
          have hi : e ≠ i := by simpa [scope] using ha
          simp [score,h i hi.symm]
        | inr p =>
          have hh := G.hol_congr (x := x) (y := y) (G.word p) fun i hi =>
            h i (by rintro rfl; exact ha (by simpa [scope] using hi))
          simp [score,loopTrace,hh]
      rw [heq,sub_self]
      positivity
  have hs := sum_le_sum (s := univ) (fun a _ => he a)
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum] at hs
  have hc : (∑ a, c a : ℕ) ≤ 49 := hl
  have hcr : ((∑ a, c a : ℕ) : ℝ) ≤ 49 := by exact_mod_cast hc
  rw [G.wilson_product,G.wilson_product,← Real.exp_sum,← Real.exp_sum,
    ← Real.exp_add,Real.exp_le_exp,← mul_sum,← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (show (∑ a, G.score x z a) - ∑ a, G.score y z a ≤ 98 by
    linarith) hb]

theorem local_psi (hb : 0 ≤ β) {e : G.E} (hl : G.load e ≤ 49)
    {x y : G.Links k} (h : ∀ i, i ≠ e → x i = y i) :
    (G.ground k hb).ψ.val x ≤ Real.exp (98*β) * (G.ground k hb).ψ.val y := by
  let R := G.ground k hb
  have he (u : G.Links k) :
      R.eigenvalue * R.ψ.val u = ∫ z, G.wilson k β (u,z) * R.ψ.val z ∂G.μ k := by
    rw [← step_apply,R.eigen]
    rfl
  apply le_of_mul_le_mul_left _ R.scale_pos
  change R.eigenvalue * R.ψ.val x ≤ R.eigenvalue * (_ * R.ψ.val y)
  rw [mul_left_comm R.eigenvalue,he,he,← integral_const_mul]
  refine integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop)) ?_
  intro z
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (G.local_kernel hb hl h z) (R.pos z).le

omit [DecidableEq G.E] in
theorem slice_mass (hb : 0 ≤ β) :
    (∫ x, (G.ground k hb).ψ.val x ^ 2 ∂G.μ k) = 1 := by
  simp only [sq,← inner_inc,real_inner_self_eq_norm_sq,(G.ground k hb).unit,one_mul]

def kick (e : G.E) (g : Color k) : G.Links k := fun i => if i = e then g else 1

theorem loop_minorization (hb : 0 ≤ β) {e : G.E} (hl : G.load e ≤ 49)
    (P : C(G.Links k, Color k)) (hp : ∀ g x, P (G.kick e g * x) = g * P x)
    (f : C(Color k,ℝ)) (hf : ∀ g, 0 ≤ f g) :
    (∫ g, f g ∂sunHaarProb k) ≤ Real.exp (98*β)^2 *
      ∫ x, (G.ground k hb).ψ.val x ^ 2 * f (P x) ∂G.μ k := by
  let R := G.ground k hb
  let F (g : Color k) (x : G.Links k) := R.ψ.val x ^ 2 * f (g * P x)
  let B (x : G.Links k) := R.ψ.val x ^ 2 * f (P x)
  have hc : Continuous (fun p : Color k × G.Links k => F p.1 p.2) := by unfold F; fun_prop
  have he : (∫ g, ∫ x, F g x ∂G.μ k ∂sunHaarProb k) = ∫ g, f g ∂sunHaarProb k := by
    rw [swap_average _ _ F hc]
    simp only [F,integral_const_mul,integral_mul_right_eq_self,integral_mul_const,R,G.slice_mass,one_mul]
  rw [← he]
  have hb' (g : Color k) : (∫ x, F g x ∂G.μ k) ≤ Real.exp (98*β)^2 * ∫ x, B x ∂G.μ k := by
    rw [← integral_mul_left_eq_self B (G.kick e g), ← integral_const_mul]
    refine integral_mono (test_integrable (hc.comp (continuous_const.prodMk continuous_id)))
      (test_integrable (by unfold B; fun_prop)) ?_
    intro x
    have hh := G.local_psi hb hl (x := x) (y := G.kick e g * x)
      (fun i hi => by simp [kick,hi])
    have hsq := pow_le_pow_left₀ (R.pos x).le hh 2
    rw [mul_pow] at hsq
    unfold F B
    dsimp only
    rw [hp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (hf _)
  have le := integral_mono (μ := sunHaarProb k)
    (test_integrable (continuous_average (G.μ k) (f := F) hc)) (integrable_const _) hb'
  simpa only [integral_const,probReal_univ,one_smul] using le

end YangMills.OS.SpatialGraph
