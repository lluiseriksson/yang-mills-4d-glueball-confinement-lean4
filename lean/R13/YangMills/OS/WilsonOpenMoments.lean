import YangMills.OS.WilsonOpenTransfer

/-!
# Log-convex time moments of the transported Wilson trace

The exponential Gram kernel is positive before restriction to invariant
tests. Positivity of every power gives a quadratic inequality that can
be summed over the real and imaginary matrix entries before taking its
discriminant.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonCylinder
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} (hb : 0 ≤ β)

theorem openStep_nonneg (v : C(G.Links k,ℝ)) :
    0 ≤ ⟪inc (G.μ k) v,inc (G.μ k) (G.openStep k hb v)⟫ := by
  rw [openStep,← pair_step,Ground.normalized,map_smul,smul_eq_mul]
  erw [pair_rankOne (G.μ k) v (G.dressing k β) (G.kinetic k β)]
  exact mul_nonneg (inv_nonneg.mpr (G.ground k hb).scale_pos.le)
    (pair_exp_nonneg _ _ (div_nonneg hb (by positivity)) _)

theorem openStep_pow_nonneg (v : C(G.Links k,ℝ)) (n : ℕ) :
    0 ≤ ⟪inc (G.μ k) v,inc (G.μ k) ((G.openStep k hb ^ n) v)⟫ := by
  induction n using Nat.twoStepInduction generalizing v with
  | zero => rw [pow_zero,Module.End.one_apply,real_inner_self_eq_norm_sq]; positivity
  | one => rw [pow_one]; exact G.openStep_nonneg hb v
  | more n ih _ =>
    rw [pow_succ',pow_succ,Module.End.mul_apply,Module.End.mul_apply,
      ← step_symm _ (G.ground k hb).symmetric]
    exact ih _

theorem openMoment_quadratic (f : C(G.Links k,ℝ)) (n : ℕ) (c : ℝ) :
    0 ≤ G.openMoment hb f n * (c*c) + 2 * G.openMoment hb f (n+1) * c +
      G.openMoment hb f (n+2) := by
  let v := (G.ground k hb).ψ.val * f
  let S := G.openStep k hb
  have h := G.openStep_pow_nonneg hb (c • v + S v) n
  have e (w : C(G.Links k,ℝ)) :
      ⟪inc (G.μ k) (S v),inc (G.μ k) w⟫ = ⟪inc (G.μ k) v,inc (G.μ k) (S w)⟫ :=
    step_symm _ (G.ground k hb).symmetric _ _
  have ep : (S ^ n) (S v) = (S ^ (n+1)) v := by rw [pow_succ,Module.End.mul_apply]
  have es (m : ℕ) : S ((S ^ m) v) = (S ^ (m+1)) v := by rw [pow_succ',Module.End.mul_apply]
  change 0 ≤ ⟪inc (G.μ k) (c • v + S v),inc (G.μ k) ((S ^ n) (c • v + S v))⟫ at h
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,ep,e,es] at h
  unfold openMoment
  unfold S v at h
  linarith only [h]

def openTrace (P : C(G.Links k,Color k)) (n : ℕ) :=
  (∑ i : Coord k, G.openMoment hb ((entry i).comp P) n) / k

theorem openTrace_eq (P : C(G.Links k,Color k)) (n : ℕ) :
    (∫ p, traceProbe k (P p.1 * (P (G.transported n p))⁻¹) ∂G.pathGibbs k hb n) =
      G.openTrace hb P n := by
  simp only [traceProbe,← entry_dot,integral_div,openTrace]
  rw [integral_finset_sum _ (fun i _ => test_integrable (by fun_prop))]
  exact congrArg (· / (k : ℝ)) (Finset.sum_congr rfl fun i _ =>
    G.transported_pair hb ((entry i).comp P) n)

theorem openTrace_logConvex (P : C(G.Links k,Color k)) (n : ℕ) :
    G.openTrace hb P (n+1) ^ 2 ≤ G.openTrace hb P n * G.openTrace hb P (n+2) := by
  have h (c : ℝ) : 0 ≤ G.openTrace hb P n * (c*c) +
      (2 * G.openTrace hb P (n+1)) * c + G.openTrace hb P (n+2) := by
    have e := div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      G.openMoment_quadratic hb ((entry i).comp P) n c) (Nat.cast_nonneg (α := ℝ) k)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
      ← Finset.mul_sum] at e
    unfold openTrace
    convert e using 1
    ring
  have d := discrim_le_zero h
  unfold discrim at d
  linarith only [d]

end YangMills.OS.SpatialGraph
