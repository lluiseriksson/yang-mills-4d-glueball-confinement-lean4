import YangMills.OS.WilsonGraphTransfer

/-!
# Stationary finite-graph Wilson paths

The path variables consist of an initial spatial slice, then independent
Haar vertex frames and new spatial slices. The weight couples adjacent
layers. Endpoint Perron factors give the vacuum boundary condition.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonSlab Filter
open scoped RealInnerProductSpace WilsonCylinder
variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ}

abbrev Layers (k n : ℕ) := Fin n → G.Frame k × G.Links k
abbrev History (k n : ℕ) := G.Links k × G.Layers k n
abbrev layerHaar (k n : ℕ) [NeZero k] : Measure (G.Layers k n) :=
  Measure.pi (fun _ => (vertexHaar G.V k).prod (G.μ k))
abbrev pathHaar (k n : ℕ) [NeZero k] : Measure (G.History k n) := (G.μ k).prod (G.layerHaar k n)

def tail {n : ℕ} (p : G.History k (n+1)) : G.History k n :=
  ((p.2 0).2,fun i => p.2 i.succ)

def last : (n : ℕ) → G.History k n → G.Links k
  | 0, p => p.1
  | n+1, p => last n (G.tail p)

def layerLog (β : ℝ) (x : G.Links k) (p : G.Frame k × G.Links k) : ℝ :=
  logWeight G.src G.dst (G.spatial k) (G.faceLog k (β/2)) β ((x,p.2),p.1)

def pathLog (β : ℝ) : (n : ℕ) → G.History k n → ℝ
  | 0, _ => 0
  | n+1, p => G.layerLog β p.1 (p.2 0) + pathLog β n (G.tail p)

omit [NeZero k] in
theorem tail_continuous (n : ℕ) : Continuous (G.tail (k := k) (n := n)) := by
  unfold tail
  fun_prop

omit [NeZero k] in
theorem last_continuous (n : ℕ) : Continuous (G.last (k := k) n) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih => exact ih.comp (G.tail_continuous n)

theorem layer_continuous (β : ℝ) (x : G.Links k) : Continuous (G.layerLog β x) :=
  (logWeight_continuous G.src G.dst (G.spatial k) (G.faceLog k (β/2)) β).comp
    ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)

theorem pathLog_continuous (k : ℕ) [NeZero k] (β : ℝ) (n : ℕ) :
    Continuous (G.pathLog (k := k) β n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine Continuous.add ((logWeight_continuous G.src G.dst (G.spatial k) (G.faceLog k (β/2)) β).comp
      (show Continuous (fun p : G.History k (n+1) => ((p.1,(p.2 0).2),(p.2 0).1)) by fun_prop))
      (ih.comp (G.tail_continuous n))

/-- Split off one temporal frame and its upper spatial slice. -/
theorem layers_succ {n : ℕ} (F : G.Layers k (n+1) → ℝ) (hF : Continuous F) :
    (∫ p, F p ∂G.layerHaar k (n+1)) =
      ∫ z, ∫ p, F (Fin.cons z p) ∂G.layerHaar k n ∂(vertexHaar G.V k).prod (G.μ k) := by
  have he := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) =>
    G.Frame k × G.Links k) (fun _ => (vertexHaar G.V k).prod (G.μ k)) 0).symm.integral_comp' F
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq] at he
  refine he.symm.trans (integral_prod _ (test_integrable (hF.comp ?_)))
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa using (continuous_fst (X := G.Frame k × G.Links k) (Y := G.Layers k n))
  | succ i => simpa only [Fin.cons_succ] using ((continuous_apply i).comp
      (continuous_snd (X := G.Frame k × G.Links k) (Y := G.Layers k n)))

theorem layer_integral (β : ℝ) (x : G.Links k) (f : G.invariant k) :
    (∫ z, Real.exp (G.layerLog β x z) * f.val z.2 ∂(vertexHaar G.V k).prod (G.μ k)) =
      step (G.μ k) (G.wilson k β) f.val x := by
  rw [integral_prod (fun z => Real.exp (G.layerLog β x z) * f.val z.2) (test_integrable
    ((G.layer_continuous β x).rexp.mul (f.val.continuous.comp continuous_snd)))]
  have he (a : G.Frame k) :
      (∫ y, Real.exp (G.layerLog β x (a,y)) * f.val y ∂G.μ k) =
        step (G.μ k) (G.wilson k β) f.val x := G.framed_step β f.property x a
  simp_rw [he]
  simp

theorem layers_integral (hb : 0 ≤ β) (f : G.invariant k) (n : ℕ) (x : G.Links k) :
    (∫ p, Real.exp (G.pathLog β n (x,p)) * f.val (G.last n (x,p)) ∂G.layerHaar k n) =
      (G.ground k hb).eigenvalue ^ n * (((G.ground k hb).act ^ n) f).val x := by
  let R := G.ground k hb
  induction n generalizing x with
  | zero => simp [pathLog, last]
  | succ n ih =>
    let g := (R.act ^ n) f
    rw [G.layers_succ (n := n)
      (fun p => Real.exp (G.pathLog β (n+1) (x,p)) * f.val (G.last (n+1) (x,p)))
      (((G.pathLog_continuous k β (n+1)).rexp.comp
      (continuous_const.prodMk continuous_id)).mul (f.val.continuous.comp
        ((G.last_continuous (n+1)).comp (continuous_const.prodMk continuous_id))))]
    have aux (z : G.Frame k × G.Links k) :
        (∫ p, Real.exp (G.pathLog β (n+1) (x,Fin.cons z p)) *
          f.val (G.last (n+1) (x,Fin.cons z p)) ∂G.layerHaar k n) =
        R.eigenvalue^n * (Real.exp (G.layerLog β x z) * g.val z.2) := by
      simp only [pathLog, last, tail, Fin.cons_zero, Fin.cons_succ, Real.exp_add, mul_assoc]
      rw [integral_const_mul, ih]
      exact mul_left_comm _ _ _
    simp_rw [aux]
    rw [integral_const_mul, G.layer_integral, pow_succ, pow_succ', Module.End.mul_apply]
    change R.eigenvalue ^ n * step (G.μ k) (G.wilson k β) g.val x =
      R.eigenvalue ^ n * R.eigenvalue * step (G.μ k) R.normalized g.val x
    rw [R.normalized_step, ContinuousMap.smul_apply, smul_eq_mul]
    have hr := R.scale_pos
    field_simp

theorem graph_path_integral (hb : 0 ≤ β) (f g : G.invariant k) (n : ℕ) :
    (∫ p, Real.exp (G.pathLog β n p) * (f.val p.1 * g.val (G.last n p)) ∂G.pathHaar k n) =
      (G.ground k hb).eigenvalue ^ n *
        ⟪state (G.μ k) (G.invariant k) f,(G.transfer k hb ^ n) (state (G.μ k) (G.invariant k) g)⟫ := by
  let R := G.ground k hb
  have hpow (m : ℕ) : (G.transfer k hb ^ m) (state (G.μ k) (G.invariant k) g) =
      state (G.μ k) (G.invariant k) ((R.act ^ m) g) := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ih,Module.End.mul_apply]
      exact R.transfer_state _
  rw [hpow, state_inner, integral_prod
    (fun p => Real.exp (G.pathLog β n p) * (f.val p.1 * g.val (G.last n p))) (test_integrable
    ((G.pathLog_continuous k β n).rexp.mul ((f.val.continuous.comp continuous_fst).mul
      (g.val.continuous.comp (G.last_continuous n))))), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp_rw [mul_left_comm (Real.exp _) (f.val x)]
  rw [integral_const_mul, G.layers_integral hb]
  exact mul_left_comm _ _ _

/-- The extra endpoint wave functions impose the stationary vacuum boundary
condition. No integration variable is fixed or identified across time. -/
def vacuumLog (hb : 0 ≤ β) (n : ℕ) (p : G.History k n) : ℝ :=
  G.pathLog β n p + Real.log ((G.ground k hb).ψ.val p.1) +
    Real.log ((G.ground k hb).ψ.val (G.last n p))

theorem vacuumLog_continuous (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) :
    Continuous (G.vacuumLog (k := k) hb n) := by
  let R := G.ground k hb
  have hc := R.ψ.val.continuous.log (fun x => (R.pos x).ne')
  exact ((G.pathLog_continuous k β n).add (hc.comp continuous_fst)).add
    (hc.comp (G.last_continuous n))

def pathGibbs (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) : Measure (G.History k n) :=
  (G.pathHaar k n).tilted (G.vacuumLog hb n)

instance path_probability (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) :
    IsProbabilityMeasure (G.pathGibbs k hb n) :=
  isProbabilityMeasure_tilted (test_integrable (G.vacuumLog_continuous k hb n).rexp)

theorem vacuum_density (hb : 0 ≤ β) (n : ℕ) (p : G.History k n) :
    Real.exp (G.vacuumLog hb n p) = Real.exp (G.pathLog β n p) *
      ((G.ground k hb).ψ.val p.1 * (G.ground k hb).ψ.val (G.last n p)) := by
  rw [vacuumLog, Real.exp_add, Real.exp_add, Real.exp_log ((G.ground k hb).pos _),
    Real.exp_log ((G.ground k hb).pos _), mul_assoc]

theorem graph_partition (k : ℕ) [NeZero k] (hb : 0 ≤ β) (n : ℕ) :
    (∫ p, Real.exp (G.vacuumLog hb n p) ∂G.pathHaar k n) = (G.ground k hb).eigenvalue ^ n := by
  let R := G.ground k hb
  simp_rw [G.vacuum_density]
  rw [G.graph_path_integral hb]
  change R.eigenvalue ^ n * ⟪R.vacuum,(R.transfer ^ n) R.vacuum⟫ = _
  erw [R.vacuum_transfer.pow_fix, R.vacuum_transfer.inner_vacuum_self, mul_one]

theorem sun_graph_gibbs_pair (hb : 0 ≤ β) (n : ℕ) (f g : G.invariant k) :
    (∫ p, f.val p.1 * g.val (G.last n p) ∂G.pathGibbs k hb n) =
      ⟪G.observable hb f,(G.transfer k hb ^ n) (G.observable hb g)⟫ := by
  let R := G.ground k hb
  have hr := R.scale_pos
  rw [pathGibbs, integral_tilted, G.graph_partition]
  have he (p : G.History k n) :
      (Real.exp (G.vacuumLog hb n p) / R.eigenvalue ^ n) • (f.val p.1 * g.val (G.last n p)) =
        (R.eigenvalue ^ n)⁻¹ * (Real.exp (G.pathLog β n p) *
          ((G.insert hb f).val p.1 * (G.insert hb g).val (G.last n p))) := by
    rw [G.vacuum_density, smul_eq_mul]
    simp only [insert, ContinuousMap.mul_apply, R, div_eq_mul_inv]
    ring
  conv_lhs => arg 2; ext p; exact he p
  rw [integral_const_mul, G.graph_path_integral hb, inv_mul_cancel_left₀ (pow_ne_zero n hr.ne')]
  rfl

theorem graph_marginals (hb : 0 ≤ β) (n : ℕ) (f : G.invariant k) :
    (∫ p, f.val p.1 ∂G.pathGibbs k hb n) = ⟪G.vacuum k hb,G.observable hb f⟫ ∧
    (∫ p, f.val (G.last n p) ∂G.pathGibbs k hb n) = ⟪G.vacuum k hb,G.observable hb f⟫ := by
  have ht := (G.ground k hb).vacuum_transfer
  have h₁ := G.sun_graph_gibbs_pair hb n f ⟨1,G.invariant_one k⟩
  have h₂ := G.sun_graph_gibbs_pair hb n ⟨1,G.invariant_one k⟩ f
  simp only [ContinuousMap.one_apply, mul_one, one_mul, G.observable_one] at h₁ h₂
  erw [ht.pow_fix, real_inner_comm] at h₁
  erw [← ht.pow_symm, ht.pow_fix] at h₂
  exact ⟨h₁,h₂⟩

/-- The reflected observable uses the same spatial orientation at the
other end of the cylinder. Both means use the same path probability. -/
def endpointCov (hb : 0 ≤ β) (f : G.invariant k) (n : ℕ) : ℝ :=
  (∫ p, f.val p.1 * f.val (G.last n p) ∂G.pathGibbs k hb n) -
    (∫ p, f.val p.1 ∂G.pathGibbs k hb n) *
      (∫ p, f.val (G.last n p) ∂G.pathGibbs k hb n)

theorem endpointCov_eq (hb : 0 ≤ β) (f : G.invariant k) (n : ℕ) :
    G.endpointCov hb f n = connCorr (G.transfer k hb) (G.vacuum k hb) (G.observable hb f) n := by
  rw [endpointCov,G.sun_graph_gibbs_pair,(G.graph_marginals hb n f).1,
    (G.graph_marginals hb n f).2,← sq]
  rfl

theorem sun_graph_gibbs_decay (hb : 0 ≤ β) (f : G.invariant k) (n : ℕ) :
    |G.endpointCov hb f n| ≤ ‖G.observable hb f‖^2 * G.rate β ^ n := by
  rw [G.endpointCov_eq]
  exact clustering_of_gap (G.ground k hb).vacuum_transfer (G.projected_bound k hb) _ _

theorem sun_graph_gibbs_pos (hb : 0 < β) (f : G.invariant k)
    (hf : ∃ x y, f.val x ≠ f.val y) (n : ℕ) : 0 < G.endpointCov hb.le f n := by
  rw [G.endpointCov_eq]
  exact (G.ground k hb.le).vacuum_transfer.connCorr_pos (G.strict_positive k hb) _
    (G.observable_fluctuates hb.le f hf) n

/-- Only the decay estimate is an input. The observable identification
and density hold on every spatial graph, including growing families. -/
theorem uniform_gap_of_gibbs_decay {I : Type*} (graphs : I → SpatialGraph)
    (hb : 0 < β) {m : ℝ} (hm : 0 < m)
    (hc : ∀ i (f : (graphs i).invariant k), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |(graphs i).endpointCov hb.le f n| ≤ C * Real.exp (-m * n)) :
    ∀ i, TransferGap ((graphs i).transfer k hb.le) ((graphs i).vacuum k hb.le)
      (Real.exp (-m)) := by
  refine uniform_gap_of_reflected_decay (fun i => ((graphs i).ground k hb.le).vacuum_transfer)
    (fun i => (graphs i).positive k hb) (fun i => (graphs i).observable hb.le) ?_
    (fun i => (graphs i).endpointCov hb.le) (fun i => (graphs i).endpointCov_eq hb.le) hm hc
  intro i
  exact ((graphs i).observable_dense k hb.le).mono (Submodule.subset_span)

end YangMills.OS.SpatialGraph
