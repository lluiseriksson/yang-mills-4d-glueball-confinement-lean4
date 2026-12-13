import YangMills.OS.SliceGround

/-!
# The vacuum path in temporal gauge

An equivalent path integral, indexed by time and spatial link only,
makes the coordinate exchanges in the two-copy expansion transparent.
-/

noncomputable section
namespace YangMills.OS.Slice.Ground
open MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsProbabilityMeasure μ] {M : Submodule ℝ C(X, ℝ)} {K : Kernel X}
  (R : Ground μ M K)

abbrev chainHaar (μ : Measure X) (n : ℕ) := Measure.pi fun _ : Fin (n+1) => μ

def chain {n : ℕ} (p : Fin (n+1) → X) :=
  ∏ i : Fin n, R.normalized (p i.castSucc,p i.succ)

omit [SecondCountableTopology X] in
theorem chain_continuous (n : ℕ) : Continuous (R.chain (n := n)) := by
  unfold chain
  exact continuous_finset_prod _ fun i _ => by fun_prop

theorem chain_pair (n : ℕ) (f g : M) :
    (∫ p, R.chain p * (f.val (p 0) * g.val (p (Fin.last n))) ∂chainHaar μ n) =
      ⟪state μ M f,(R.transfer ^ n) (state μ M g)⟫ := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero,ContinuousLinearMap.one_apply,state_inner]
    have h := (measurePreserving_piUnique (X := fun _ : Fin 1 => X)
      (fun _ => μ)).integral_comp' (fun x => f.val x * g.val x)
    simpa only [chain,Fin.last_zero,Fintype.prod_empty,one_mul] using h
  | succ n ih =>
    let F (p : Fin (n+2) → X) := R.chain p * (f.val (p 0) * g.val (p (Fin.last (n+1))))
    have he := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+2) => X)
      (fun _ => μ) 0).symm.integral_comp' F
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq] at he
    have hc : Continuous (fun z : X × (Fin (n+1) → X) => F (Fin.cons z.1 z.2)) := by
      have hF : Continuous F := (R.chain_continuous _).mul (by fun_prop)
      refine hF.comp (show Continuous (fun z : X × (Fin (n+1) → X) =>
        (Fin.cons z.1 z.2 : Fin (n+2) → X)) from ?_)
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (continuous_fst (X := X) (Y := Fin (n+1) → X))
      | succ i => simpa only [Fin.cons_succ] using ((continuous_apply i).comp
          (continuous_snd (X := X) (Y := Fin (n+1) → X)))
    erw [pow_succ',ContinuousLinearMap.mul_apply,← R.vacuum_transfer.symm,
      R.transfer_state,← ih]
    refine he.symm.trans ((integral_prod_symm _ (test_integrable hc)).trans ?_)
    apply integral_congr_ae
    filter_upwards [] with p
    have eq (x : X) : F (Fin.cons x p) =
        R.normalized (p 0,x) * f.val x * (R.chain p * g.val (p (Fin.last n))) := by
      unfold F chain
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc,
        ← Fin.succ_last, R.symmetric x]
      ring
    simp_rw [eq]
    rw [integral_mul_const,← step_apply μ R.normalized, mul_left_comm (step μ _ _ _)]
    rfl

def density {n : ℕ} (p : Fin (n+1) → X) :=
  R.chain p * (R.ψ.val (p 0) * R.ψ.val (p (Fin.last n)))

omit [SecondCountableTopology X] in
theorem density_continuous (n : ℕ) : Continuous (R.density (n := n)) :=
  (R.chain_continuous _).mul (by fun_prop)

theorem density_mass (n : ℕ) : (∫ p, R.density p ∂chainHaar μ n) = 1 := by
  unfold density
  rw [R.chain_pair]
  change ⟪R.vacuum,(R.transfer ^ n) R.vacuum⟫ = _
  erw [R.vacuum_transfer.pow_fix,R.vacuum_transfer.inner_vacuum_self]

/-- Difference of the two lower insertions times the first upper insertion.
Swapping only the lower endpoints changes the sign. -/
def difference (f : C(X, ℝ)) {n : ℕ} (p : (Fin (n+1) → X) × (Fin (n+1) → X)) :=
  (f (p.1 0) - f (p.2 0)) * f (p.1 (Fin.last n))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem difference_bound (f : C(X, ℝ)) {n : ℕ} (p : (Fin (n+1) → X) × (Fin (n+1) → X)) :
    |difference f p| ≤ (‖f‖ + ‖f‖) * ‖f‖ := by
  have h (x : X) : |f x| ≤ ‖f‖ := (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)
  rw [difference,abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add (h _) (h _))) (h _) (abs_nonneg _)
    (by positivity)

set_option maxHeartbeats 600000 in
theorem doubled_pair (n : ℕ) (f g : M) (hg : g.val = R.ψ.val * f.val) :
    (∫ p, R.density p.1 * R.density p.2 * difference f.val p
      ∂(chainHaar μ n).prod (chainHaar μ n)) =
      connCorr R.transfer R.vacuum (state μ M g) n := by
  let L (x : Fin (n+1) → X) (u v : M) := R.chain x * (u.val (x 0) * v.val (x (Fin.last n)))
  have he (p : (Fin (n+1) → X) × (Fin (n+1) → X)) :
      R.density p.1 * R.density p.2 * difference f.val p =
      L p.1 g g * L p.2 R.ψ R.ψ - L p.1 R.ψ g * L p.2 g R.ψ := by
    simp only [L,density,difference,hg,ContinuousMap.mul_apply]
    ring
  have hi (u v w z : M) : Integrable (fun p => L p.1 u v * L p.2 w z)
      ((chainHaar μ n).prod (chainHaar μ n)) := by
    have hc (a b : M) : Continuous (fun x => L x a b) := (R.chain_continuous _).mul (by fun_prop)
    exact test_integrable (((hc _ _).comp continuous_fst).mul ((hc _ _).comp continuous_snd))
  simp_rw [he]
  rw [integral_sub (hi _ _ _ _) (hi _ _ _ _),
    integral_prod_mul (fun x => L x g g) (fun x => L x R.ψ R.ψ),
    integral_prod_mul (fun x => L x R.ψ g) (fun x => L x g R.ψ)]
  unfold L
  rw [R.chain_pair,R.chain_pair,R.chain_pair,R.chain_pair,connCorr]
  have ht := R.vacuum_transfer
  unfold vacuum at *
  erw [ht.pow_fix,ht.inner_vacuum_self,← ht.pow_symm n (state μ M R.ψ) (state μ M g),ht.pow_fix,
    real_inner_comm (state μ M g) (state μ M R.ψ),mul_one,sq]
  rfl

end YangMills.OS.Slice.Ground
