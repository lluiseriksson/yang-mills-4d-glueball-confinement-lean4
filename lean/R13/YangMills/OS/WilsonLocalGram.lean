import YangMills.OS.WilsonThermoLimit

/-!
# Local control of small Wilson quadratic forms

The normalized kernel here acts on *all* slice functions in temporal gauge.
Decreasing the coefficient of just one real matrix entry preserves positivity.
A second order remainder estimate then controls insertion of this entry
uniformly in the spatial volume.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonCylinder
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} (hb : 0 < β)

def quad (f : C(G.Links k,ℝ)) := pair (G.μ k) f f (G.ground k hb.le).normalized

theorem quad_nonneg (f : C(G.Links k,ℝ)) : 0 ≤ G.quad hb f := by
  rw [quad,Ground.normalized,map_smul,smul_eq_mul]
  erw [pair_rankOne (G.μ k) f (G.dressing k β) (G.kinetic k β)]
  exact mul_nonneg (inv_nonneg.mpr (G.ground k hb.le).scale_pos.le)
    (pair_exp_nonneg _ _ (div_nonneg hb.le (by positivity)) _)

theorem quad_le (f : C(G.Links k,ℝ)) : G.quad hb f ≤ ‖inc (G.μ k) f‖^2 := by
  let R := G.ground k hb.le
  rw [quad,pair_step,sq]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((schur_norm _ R.symmetric R.positive_entries R.pos zero_le_one
      (fun x => by rw [R.fixed]; exact le_rfl) f).trans_eq (one_mul _)) (norm_nonneg _))

theorem step_quad (f : C(G.Links k,ℝ)) :
    ‖inc (G.μ k) (step (G.μ k) (G.ground k hb.le).normalized f)‖^2 ≤ G.quad hb f := by
  let μ := G.μ k
  let R := G.ground k hb.le
  let g := step μ R.normalized f
  have h := G.quad_nonneg hb (f-g)
  rw [quad,pair_step,map_sub,map_sub,map_sub,inner_sub_left,inner_sub_right,
    inner_sub_right,← step_symm μ R.symmetric f g] at h
  have hg := G.quad_le hb g
  rw [quad,pair_step] at hg
  rw [quad,pair_step]
  change ‖inc μ g‖ ^ 2 ≤ ⟪inc μ f,inc μ g⟫
  rw [← real_inner_self_eq_norm_sq] at hg ⊢
  change 0 ≤ ⟪inc μ f,inc μ g⟫ - ⟪inc μ g,inc μ g⟫ -
    (⟪inc μ g,inc μ g⟫ - ⟪inc μ g,inc μ (step μ R.normalized g)⟫) at h
  linarith only [h,hg]

private theorem tilt_gram {X I : Type} [TopologicalSpace X] [Fintype I]
    (φ : I → C(X,ℝ)) (i : I) {t s : ℝ} (ht : 0 ≤ t) (hs : s ≤ t) :
    ∃ ψ : I → C(X,ℝ), gram 1 ψ = gram t φ - s • rankOne (φ i) := by
  classical
  let c (j : I) := t - if j = i then s else 0
  have hc (j : I) : 0 ≤ c j := by unfold c; split <;> linarith
  refine ⟨fun j => Real.sqrt (c j) • φ j, ?_⟩
  ext ⟨x,y⟩
  rw [gram_apply,one_mul,ContinuousMap.sub_apply,gram_apply,Finset.mul_sum]
  have h (j : I) :
      (Real.sqrt (c j) • φ j) x * (Real.sqrt (c j) • φ j) y =
      t * (φ j x * φ j y) - if j = i then s * (φ j x * φ j y) else 0 := by
    rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_mul_mul_comm,← sq,Real.sq_sqrt (hc j)]
    unfold c
    split <;> ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem quad_tilt (i : G.E × Coord k) {s : ℝ} (hs : s ≤ β / k) (f : C(G.Links k,ℝ)) :
    0 ≤ pair (G.μ k) f f ((G.ground k hb.le).normalized *
      NormedSpace.exp ((-s) • rankOne (G.coordLink i))) := by
  obtain ⟨ψ,hψ⟩ := tilt_gram G.coordLink i (div_nonneg hb.le (by positivity)) hs
  have he : G.wilson k β * NormedSpace.exp ((-s) • rankOne (G.coordLink i)) =
      NormedSpace.exp (gram 1 ψ) * rankOne (G.dressing k β) := by
    rw [hψ,wilson,kinetic,sub_eq_add_neg,← neg_smul,NormedSpace.exp_add_of_commute
      (Commute.all _ _),mul_right_comm]
  rw [Ground.normalized,smul_mul_assoc,he,map_smul,smul_eq_mul,pair_rankOne]
  exact mul_nonneg (inv_nonneg.mpr (G.ground k hb.le).scale_pos.le)
    (pair_exp_nonneg _ _ zero_le_one _)

theorem quad_error (f : C(G.Links k,ℝ)) (E : Kernel (G.Links k)) {b : ℝ} (hb' : 0 ≤ b)
    (he : ∀ p, |E p| ≤ b) :
    pair (G.μ k) f f ((G.ground k hb.le).normalized * E) ≤ b * ‖inc (G.μ k) f‖^2 := by
  let g : C(G.Links k,ℝ) := ⟨fun x => |f x|, by fun_prop⟩
  have hg : ‖inc (G.μ k) g‖^2 = ‖inc (G.μ k) f‖^2 := by
    simp only [← real_inner_self_eq_norm_sq,inner_inc,g,ContinuousMap.coe_mk,← sq, sq_abs]
  rw [← hg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.quad_le hb g) hb')
  let R := G.ground k hb.le
  rw [pair_apply,quad,pair_apply,← integral_const_mul]
  refine integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop)) ?_
  intro p
  dsimp only [ContinuousMap.mul_apply,g,ContinuousMap.coe_mk]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_mul,abs_of_nonneg (R.positive_entries p)]
  calc
    _ ≤ |f p.1| * |f p.2| * (R.normalized p * b) := by
      gcongr
      · exact R.positive_entries p
      · exact he p
    _ = _ := by ring

theorem quad_entry (p : Coord k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : SpatialGraph) (i : G.E) (f : C(G.Links k,ℝ)),
      G.quad hb (f * G.coordLink (i,p)) ≤ ε * ‖inc (G.μ k) f‖^2 + C * G.quad hb f := by
  let M := ‖entry p‖^2 + 1
  have hm : 0 < M := by unfold M; positivity
  let s := min (β/k) (min (1/M) (ε/M^2))
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hs : 0 < s := by unfold s; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs₁ : s * M ≤ 1 := (le_div_iff₀ hm).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hs₂ : s * M^2 ≤ ε := (le_div_iff₀ (sq_pos_of_pos hm)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨s⁻¹, inv_pos.mpr hs, fun G i f => ?_⟩
  let g : C(G.Links k,ℝ) := G.coordLink (i,p)
  let A := NormedSpace.exp ((-s) • rankOne g)
  let E := A - 1 + s • rankOne g
  have he (z) : |E z| ≤ s * ε := by
    let x := -s * (g z.1 * g z.2)
    have hg (u) : |g u| ≤ ‖entry p‖ := (entry p).norm_coe_le_norm (u i)
    have hx : |x| ≤ s * M := by
      rw [show x = -s * (g z.1 * g z.2) from rfl,abs_mul,abs_neg,abs_of_pos hs,abs_mul]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul (hg _) (hg _) (abs_nonneg _) (norm_nonneg _)).trans
        (by unfold M; nlinarith)) hs.le
    have e : E z = Real.exp x - 1 - x := by
      simp only [E,A,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
        exp_apply,ContinuousMap.smul_apply,smul_eq_mul,rankOne,ContinuousMap.coe_mk,x,neg_mul]
      ring
    rw [e]
    refine (Real.abs_exp_sub_one_sub_id_le (hx.trans hs₁)).trans ?_
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs,mul_pow s M] at h
    exact h.trans (by rw [sq s,mul_assoc]; exact mul_le_mul_of_nonneg_left hs₂ hs.le)
  have ht := G.quad_tilt hb (i,p) (show s ≤ β/k from min_le_left _ _) f
  have hr := G.quad_error hb f E (mul_nonneg hs.le hε.le) he
  rw [show E = A - 1 + s • rankOne g from rfl,mul_add,mul_sub,mul_one,mul_smul_comm,
    map_add,map_sub,map_smul,smul_eq_mul,pair_rankOne] at hr
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add,mul_inv_cancel_left₀ hs.ne']
  unfold quad
  unfold A g at hr
  linarith only [hr,ht]

end YangMills.OS.SpatialGraph
