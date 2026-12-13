import YangMills.OS.WilsonSquareTransfer

/-!
# Open time paths with a spatial plaquette

A path consists of the initial square and n pairs of a temporal frame and
a new square. Integrate over a single finite product of Haar measures.
Adjacent steps each contribute half of their common spatial plaquette.
-/

noncomputable section
namespace YangMills.OS.WilsonSlab.Cube
open MeasureTheory Slice
open scoped RealInnerProductSpace WilsonCylinder
variable {k : ℕ} [NeZero k] {β : ℝ}

abbrev Layers (k n : ℕ) := Fin n → SliceLinks k × SliceLinks k
abbrev History (k n : ℕ) := SliceLinks k × Layers k n
abbrev layerHaar (k n : ℕ) [NeZero k] : Measure (Layers k n) :=
  Measure.pi (fun _ => (μ k).prod (μ k))
abbrev pathHaar (k n : ℕ) [NeZero k] : Measure (History k n) := (μ k).prod (layerHaar k n)

def tail {n : ℕ} (p : History k (n+1)) : History k n :=
  ((p.2 0).2,fun i => p.2 i.succ)

def last : (n : ℕ) → History k n → SliceLinks k
  | 0, p => p.1
  | n+1, p => last n (tail p)

def layerLog (β : ℝ) (x : SliceLinks k) (p : SliceLinks k × SliceLinks k) : ℝ :=
  logWeight src dst (spatial k) (faceLog k (β/2)) β ((x,p.2),p.1)

def pathLog (β : ℝ) : (n : ℕ) → History k n → ℝ
  | 0, _ => 0
  | n+1, p => layerLog β p.1 (p.2 0) + pathLog β n (tail p)

omit [NeZero k] in
theorem tail_continuous (n : ℕ) : Continuous (tail (k := k) (n := n)) := by
  unfold tail
  fun_prop

omit [NeZero k] in
theorem last_continuous (n : ℕ) : Continuous (last (k := k) n) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih => exact ih.comp (tail_continuous n)

theorem layer_continuous (β : ℝ) (x : SliceLinks k) : Continuous (layerLog β x) :=
  (logWeight_continuous src dst (spatial k) (faceLog k (β/2)) β).comp
    ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)

theorem pathLog_continuous (k : ℕ) [NeZero k] (β : ℝ) (n : ℕ) :
    Continuous (pathLog (k := k) β n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine Continuous.add ((logWeight_continuous src dst (spatial k) (faceLog k (β/2)) β).comp
      (show Continuous (fun p : History k (n+1) => ((p.1,(p.2 0).2),(p.2 0).1)) by fun_prop))
      (ih.comp (tail_continuous n))

/-- Split off one temporal frame and its upper spatial slice. -/
theorem layers_succ {n : ℕ} (F : Layers k (n+1) → ℝ) (hF : Continuous F) :
    (∫ p, F p ∂layerHaar k (n+1)) =
      ∫ z, ∫ p, F (Fin.cons z p) ∂layerHaar k n ∂(μ k).prod (μ k) := by
  have he := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) =>
    SliceLinks k × SliceLinks k) (fun _ => (μ k).prod (μ k)) 0).symm.integral_comp' F
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq] at he
  refine he.symm.trans (integral_prod _ (test_integrable (hF.comp ?_)))
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa using (continuous_fst (X := SliceLinks k × SliceLinks k) (Y := Layers k n))
  | succ i => simpa only [Fin.cons_succ] using ((continuous_apply i).comp
      (continuous_snd (X := SliceLinks k × SliceLinks k) (Y := Layers k n)))

theorem layer_integral (β : ℝ) (x : SliceLinks k) (f : invariant k) :
    (∫ z, Real.exp (layerLog β x z) * f.val z.2 ∂(μ k).prod (μ k)) =
      step (μ k) (wilson k β) f.val x := by
  rw [integral_prod (fun z => Real.exp (layerLog β x z) * f.val z.2) (test_integrable
    ((layer_continuous β x).rexp.mul (f.val.continuous.comp continuous_snd)))]
  have he (a : SliceLinks k) :
      (∫ y, Real.exp (layerLog β x (a,y)) * f.val y ∂μ k) =
        step (μ k) (wilson k β) f.val x := framed_step β f.property x a
  simp_rw [he]
  simp

theorem layers_integral (hb : 0 ≤ β) (f : invariant k) (n : ℕ) (x : SliceLinks k) :
    (∫ p, Real.exp (pathLog β n (x,p)) * f.val (last n (x,p)) ∂layerHaar k n) =
      (ground k hb).eigenvalue ^ n * (((ground k hb).act ^ n) f).val x := by
  let G := ground k hb
  induction n generalizing x with
  | zero => simp [pathLog, last]
  | succ n ih =>
    let g := (G.act ^ n) f
    rw [layers_succ (n := n)
      (fun p => Real.exp (pathLog β (n+1) (x,p)) * f.val (last (n+1) (x,p)))
      (((pathLog_continuous k β (n+1)).rexp.comp
      (continuous_const.prodMk continuous_id)).mul (f.val.continuous.comp
        ((last_continuous (n+1)).comp (continuous_const.prodMk continuous_id))))]
    have aux (z : SliceLinks k × SliceLinks k) :
        (∫ p, Real.exp (pathLog β (n+1) (x,Fin.cons z p)) *
          f.val (last (n+1) (x,Fin.cons z p)) ∂layerHaar k n) =
        G.eigenvalue^n * (Real.exp (layerLog β x z) * g.val z.2) := by
      simp only [pathLog, last, tail, Fin.cons_zero, Fin.cons_succ, Real.exp_add, mul_assoc]
      rw [integral_const_mul, ih]
      exact mul_left_comm _ _ _
    simp_rw [aux]
    rw [integral_const_mul, layer_integral, pow_succ, pow_succ', Module.End.mul_apply]
    change G.eigenvalue ^ n * step (μ k) (wilson k β) g.val x =
      G.eigenvalue ^ n * G.eigenvalue * step (μ k) G.normalized g.val x
    rw [G.normalized_step, ContinuousMap.smul_apply, smul_eq_mul]
    have hr := G.scale_pos
    field_simp

theorem square_path_integral (hb : 0 ≤ β) (f g : invariant k) (n : ℕ) :
    (∫ p, Real.exp (pathLog β n p) * (f.val p.1 * g.val (last n p)) ∂pathHaar k n) =
      (ground k hb).eigenvalue ^ n *
        ⟪state (μ k) (invariant k) f,(transfer k hb ^ n) (state (μ k) (invariant k) g)⟫ := by
  let G := ground k hb
  have hpow (m : ℕ) : (transfer k hb ^ m) (state (μ k) (invariant k) g) =
      state (μ k) (invariant k) ((G.act ^ m) g) := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ih,Module.End.mul_apply]
      exact G.transfer_state _
  rw [hpow, state_inner, integral_prod
    (fun p => Real.exp (pathLog β n p) * (f.val p.1 * g.val (last n p))) (test_integrable
    ((pathLog_continuous k β n).rexp.mul ((f.val.continuous.comp continuous_fst).mul
      (g.val.continuous.comp (last_continuous n))))), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp_rw [mul_left_comm (Real.exp _) (f.val x)]
  rw [integral_const_mul, layers_integral hb]
  exact mul_left_comm _ _ _

/-- The extra endpoint wave functions impose the stationary vacuum boundary
condition. No integration variable is fixed or identified across time. -/
def vacuumLog (hb : 0 ≤ β) (n : ℕ) (p : History k n) : ℝ :=
  pathLog β n p + Real.log ((ground k hb).ψ.val p.1) +
    Real.log ((ground k hb).ψ.val (last n p))

theorem vacuumLog_continuous (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) :
    Continuous (vacuumLog (k := k) hb n) := by
  let G := ground k hb
  have hc := G.ψ.val.continuous.log (fun x => (G.pos x).ne')
  exact ((pathLog_continuous k β n).add (hc.comp continuous_fst)).add
    (hc.comp (last_continuous n))

def pathGibbs (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) : Measure (History k n) :=
  (pathHaar k n).tilted (vacuumLog hb n)

instance path_probability (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) :
    IsProbabilityMeasure (pathGibbs k hb n) :=
  isProbabilityMeasure_tilted (test_integrable (vacuumLog_continuous k hb n).rexp)

theorem vacuum_density (hb : 0 ≤ β) (n : ℕ) (p : History k n) :
    Real.exp (vacuumLog hb n p) = Real.exp (pathLog β n p) *
      ((ground k hb).ψ.val p.1 * (ground k hb).ψ.val (last n p)) := by
  rw [vacuumLog, Real.exp_add, Real.exp_add, Real.exp_log ((ground k hb).pos _),
    Real.exp_log ((ground k hb).pos _), mul_assoc]

theorem square_partition (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) :
    (∫ p, Real.exp (vacuumLog hb n p) ∂pathHaar k n) = (ground k hb).eigenvalue ^ n := by
  let G := ground k hb
  simp_rw [vacuum_density]
  rw [square_path_integral hb]
  change G.eigenvalue ^ n * ⟪G.vacuum,(G.transfer ^ n) G.vacuum⟫ = _
  erw [G.vacuum_transfer.pow_fix, G.vacuum_transfer.inner_vacuum_self, mul_one]

def insert (hb : 0 ≤ β) (f : invariant k) : invariant k :=
  ⟨(ground k hb).ψ.val * f.val, fun a x =>
    congrArg₂ (· * ·) ((ground k hb).ψ.property a x) (f.property a x)⟩

def observable (hb : 0 ≤ β) (f : invariant k) : Hilbert k :=
  state (μ k) (invariant k) (insert hb f)

theorem sun_square_gibbs_pair (hb : 0 ≤ β) (n : ℕ) (f g : invariant k) :
    (∫ p, f.val p.1 * g.val (last n p) ∂pathGibbs k hb n) =
      ⟪observable hb f,(transfer k hb ^ n) (observable hb g)⟫ := by
  let G := ground k hb
  have hr := G.scale_pos
  rw [pathGibbs, integral_tilted, square_partition]
  have he (p : History k n) :
      (Real.exp (vacuumLog hb n p) / G.eigenvalue ^ n) • (f.val p.1 * g.val (last n p)) =
        (G.eigenvalue ^ n)⁻¹ * (Real.exp (pathLog β n p) *
          ((insert hb f).val p.1 * (insert hb g).val (last n p))) := by
    rw [vacuum_density, smul_eq_mul]
    simp only [insert, ContinuousMap.mul_apply, G, div_eq_mul_inv]
    ring
  conv_lhs => arg 2; ext p; exact he p
  rw [integral_const_mul, square_path_integral hb, inv_mul_cancel_left₀ (pow_ne_zero n hr.ne')]
  rfl

theorem observable_one (k : ℕ) [NeZero k] (hb : 0 ≤ β) :
    observable hb ⟨1,invariant_one k⟩ = vacuum k hb := by
  have e : insert hb ⟨1,invariant_one k⟩ = (ground k hb).ψ :=
    Subtype.ext (mul_one _)
  rw [observable, e]
  rfl

theorem square_marginals (hb : 0 ≤ β) (n : ℕ) (f : invariant k) :
    (∫ p, f.val p.1 ∂pathGibbs k hb n) = ⟪vacuum k hb,observable hb f⟫ ∧
    (∫ p, f.val (last n p) ∂pathGibbs k hb n) = ⟪vacuum k hb,observable hb f⟫ := by
  have ht := (ground k hb).vacuum_transfer
  have h₁ := sun_square_gibbs_pair hb n f ⟨1,invariant_one k⟩
  have h₂ := sun_square_gibbs_pair hb n ⟨1,invariant_one k⟩ f
  simp only [ContinuousMap.one_apply, mul_one, one_mul, observable_one] at h₁ h₂
  erw [ht.pow_fix, real_inner_comm] at h₁
  erw [← ht.pow_symm, ht.pow_fix] at h₂
  exact ⟨h₁,h₂⟩

/-- Connected endpoint correlation under the single joint probability
measure on the n-step open cylinder. -/
theorem sun_square_gibbs_decay (hb : 0 ≤ β) (n : ℕ) (f : invariant k) :
    |(∫ p, f.val p.1 * f.val (last n p) ∂pathGibbs k hb n) -
      (∫ p, f.val p.1 ∂pathGibbs k hb n) * (∫ p, f.val (last n p) ∂pathGibbs k hb n)| ≤
      ‖observable hb f‖^2 * (1 - Real.exp (-8*β))^n := by
  rw [sun_square_gibbs_pair, (square_marginals hb n f).1, (square_marginals hb n f).2, ← sq]
  exact square_clustering hb _ _

end YangMills.OS.WilsonSlab.Cube
