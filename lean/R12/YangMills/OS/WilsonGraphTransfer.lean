import YangMills.OS.WilsonGraphKernel
import YangMills.OS.TemporalGap
import YangMills.OS.WilsonSquareCorrelation

/-!
# Physical transfer on finite SU(k) graphs

The projected norm is strictly positive exactly when some edge has a
return path avoiding it. This criterion does not depend on which loops
are included in the action. In particular it handles the tree exception.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice
open scoped RealInnerProductSpace WilsonCylinder

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ}

theorem ground_exists (k : ℕ) [NeZero k] (hb : 0 ≤ β) :
    Nonempty (Ground (G.μ k) (G.invariant k) (G.wilson k β)) := by
  have B := G.wilson_bounds k hb
  obtain ⟨h,r,hm,hp,hr,hu,he⟩ := B.perron (G.μ k) 1 (G.invariant k) (G.invariant_closed k)
    (G.invariant_one k) (G.wilson_stable β)
  exact ⟨⟨⟨h,hm⟩,r,hp,hr,hu,he,G.wilson_symm k β,
    fun p => B.pos.le.trans (B.range p).1, G.wilson_stable β⟩⟩

def ground (k : ℕ) [NeZero k] (hb : 0 ≤ β) := Classical.choice (G.ground_exists k hb)

abbrev transfer (k : ℕ) [NeZero k] (hb : 0 ≤ β) : G.Hilbert k →L[ℝ] G.Hilbert k :=
  (G.ground k hb).transfer

abbrev vacuum (k : ℕ) [NeZero k] (hb : 0 ≤ β) : G.Hilbert k := (G.ground k hb).vacuum

theorem vacuum_varies (hf : G.HasFaceWitness) (hk : 2 ≤ k) (hb : 0 < β) :
    ∃ x y, (G.ground k hb.le).ψ.val x ≠ (G.ground k hb.le).ψ.val y := by
  let R := G.ground k hb.le
  by_contra! h
  have eq (x : G.Links k) : G.mass k β x = R.eigenvalue := by
    have e := congrArg (fun f : C(G.Links k, ℝ) => f x) R.eigen
    change step (G.μ k) (G.wilson k β) R.ψ.val x = R.eigenvalue * R.ψ.val x at e
    rw [step_apply] at e
    have hc (y : G.Links k) : R.ψ.val y = R.ψ.val x := h y x
    conv_lhs at e => arg 2; ext y; rw [hc y]
    rw [integral_mul_const] at e
    exact mul_right_cancel₀ (R.pos x).ne' e
  obtain ⟨x,y,hxy⟩ := G.mass_varies hf hk hb
  exact hxy.ne ((eq x).trans (eq y).symm)

theorem strict_positive (k : ℕ) [NeZero k] (hb : 0 < β)
    (v : G.Hilbert k) (hv : v ≠ 0) : 0 < ⟪v,G.transfer k hb.le v⟫ := by
  have ht : 0 < β / k := div_pos hb (by exact_mod_cast NeZero.pos k)
  let R := G.ground k hb.le
  refine strict_of_gram (G.μ k) G.coordLink ht (G.coord_separates k) (G.dressing k β)
    (G.dressing_pos β) R.transfer (inv_pos.mpr R.scale_pos) ?_ v hv
  intro f
  rw [R.matrix_element]
  erw [pair_rankOne (G.μ k) f.val (G.dressing k β) (G.kinetic k β)]
  rfl

theorem positive (k : ℕ) [NeZero k] (hb : 0 < β) : (G.transfer k hb.le).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(G.ground k hb.le).vacuum_transfer.symm, fun v => ?_⟩
  rw [real_inner_comm]
  by_cases hv : v = 0
  · simp [hv]
  · exact (G.strict_positive k hb v hv).le

def rate (β : ℝ) := 1 - Real.exp (-2 * Fintype.card G.E * β)

theorem projected_bound (k : ℕ) [NeZero k] (hb : 0 ≤ β) :
    ‖projectedTransfer (G.transfer k hb) (G.vacuum k hb)‖ ≤ G.rate β := by
  have h := (G.ground k hb).gap (G.kinetic_bounds k hb)
    ⟨G.dressing k β,G.dressing_invariant k β⟩ (G.dressing_pos β) rfl
  rw [← Real.exp_sub, show -(Fintype.card G.E : ℝ)*β - Fintype.card G.E*β =
    -2 * Fintype.card G.E * β by ring] at h
  exact h

theorem sun_graph_gap (k : ℕ) [NeZero k] (hb : 0 < β) :
    TransferGap (G.transfer k hb.le) (G.vacuum k hb.le) (G.rate β) :=
  (G.ground k hb.le).vacuum_transfer.gap (G.positive k hb) (G.projected_bound k hb.le)
    (sub_lt_self _ (Real.exp_pos _))

def insert (hb : 0 ≤ β) (f : G.invariant k) : G.invariant k :=
  ⟨(G.ground k hb).ψ.val * f.val, fun a x =>
    congrArg₂ (· * ·) ((G.ground k hb).ψ.property a x) (f.property a x)⟩

def observable (hb : 0 ≤ β) (f : G.invariant k) : G.Hilbert k :=
  state (G.μ k) (G.invariant k) (G.insert hb f)

theorem observable_one (k : ℕ) [NeZero k] (hb : 0 ≤ β) :
    G.observable hb ⟨1,G.invariant_one k⟩ = G.vacuum k hb := by
  have e : G.insert hb ⟨1,G.invariant_one k⟩ = (G.ground k hb).ψ := Subtype.ext (mul_one _)
  rw [observable, e]
  rfl

/-- Division by the strictly positive continuous Perron function recovers
every undressed continuous test. This supplies totality for clustering. -/
theorem observable_dense (k : ℕ) [NeZero k] (hb : 0 ≤ β) :
    DenseRange (G.observable (k := k) hb) := by
  let R := G.ground k hb
  refine (state_dense (G.μ k) (G.invariant k)).mono ?_
  rintro _ ⟨f,rfl⟩
  let g : G.invariant k := ⟨⟨fun x => f.val x / R.ψ.val x,
    f.val.continuous.div R.ψ.val.continuous (fun x => (R.pos x).ne')⟩,
    fun a x => congrArg₂ (· / ·) (f.property a x) (R.ψ.property a x)⟩
  refine ⟨g,congrArg (state (G.μ k) (G.invariant k)) (show G.insert hb g = f from ?_)⟩
  exact Subtype.ext (ContinuousMap.ext fun x => mul_div_cancel₀ _ (R.pos x).ne')

theorem observable_fluctuates (hb : 0 ≤ β) (f : G.invariant k)
    (hf : ∃ x y, f.val x ≠ f.val y) (c : ℝ) :
    G.observable hb f ≠ c • G.vacuum k hb := by
  intro he
  let R := G.ground k hb
  have eq : inc (G.μ k) (G.insert hb f).val = inc (G.μ k) (c • R.ψ.val) := by
    rw [map_smul]
    exact congrArg Subtype.val he
  have hh := ContinuousMap.toLp_injective (G.μ k) (𝕜 := ℝ) eq
  have hc (x : G.Links k) : f.val x = c := by
    apply mul_left_cancel₀ (R.pos x).ne'
    rw [mul_comm _ c]
    exact congrArg (fun f : C(G.Links k, ℝ) => f x) hh
  obtain ⟨x,y,hxy⟩ := hf
  exact hxy ((hc x).trans (hc y).symm)

theorem projected_pos (h : G.HasCycle) (hk : 2 ≤ k) (hb : 0 < β) :
    0 < ‖projectedTransfer (G.transfer k hb.le) (G.vacuum k hb.le)‖ := by
  obtain ⟨e,w,hw,he⟩ := h
  let f : G.invariant k := ⟨G.loopTrace k ((e,true)::w),
    G.loop_invariant (u := G.src e) (by rw [Walk, IsWalk]; exact ⟨rfl,hw⟩)⟩
  obtain ⟨x,hx⟩ := G.loop_lt hk e he
  have hf : ∃ x y, f.val x ≠ f.val y := ⟨x,1,(hx.trans_eq (G.loop_one k _).symm).ne⟩
  let R := G.ground k hb.le
  let u := G.observable hb.le f
  have hv := sub_ne_zero.mpr (G.observable_fluctuates hb.le f hf ⟪R.vacuum,u⟫)
  exact WilsonCylinder.projected_norm_pos R.transfer
    (WilsonSlab.Cube.center_orthogonal R.vacuum_transfer u) (G.strict_positive k hb _ hv)

/-- On a forest the physical space consists of the vacuum line alone. -/
theorem forest_projected_zero (h : ¬ G.HasCycle) (k : ℕ) [NeZero k] (hb : 0 ≤ β) :
    projectedTransfer (G.transfer k hb) (G.vacuum k hb) = 0 := by
  let R := G.ground k hb
  let S := projectedTransfer R.transfer R.vacuum
  apply ContinuousLinearMap.ext
  intro v
  change S v = 0
  refine (G.observable_dense k hb).induction_on v (isClosed_eq (by fun_prop) continuous_const) ?_
  intro f
  have hc : G.insert hb f = f.val 1 • R.ψ := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    obtain ⟨a,ha⟩ := G.gauge_trivial h x
    have e := f.property a x
    rw [ha] at e
    change R.ψ.val x * f.val x = f.val 1 * R.ψ.val x
    rw [e,mul_comm]
  change S (state (G.μ k) (G.invariant k) (G.insert hb f)) = 0
  erw [hc,map_smul,map_smul,R.vacuum_transfer.projected_vacuum,smul_zero]

theorem projected_ne_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (hp : 0 < ‖projectedTransfer T Ω‖) :
    projectedTransfer T Ω ≠ 0 := norm_pos_iff.mp hp

theorem projected_pos_iff (hk : 2 ≤ k) (hb : 0 < β) :
    0 < ‖projectedTransfer (G.transfer k hb.le) (G.vacuum k hb.le)‖ ↔ G.HasCycle :=
  ⟨fun hp => Classical.byContradiction fun hn =>
    projected_ne_zero hp (G.forest_projected_zero hn k hb.le),
    fun h => G.projected_pos h hk hb⟩

theorem sun_graph_strict_gap (h : G.HasCycle) (hk : 2 ≤ k) (hb : 0 < β) :
    TransferGap (G.transfer k hb.le) (G.vacuum k hb.le) (G.rate β) ∧
    0 < ‖projectedTransfer (G.transfer k hb.le) (G.vacuum k hb.le)‖ :=
  ⟨G.sun_graph_gap k hb,G.projected_pos h hk hb⟩

end YangMills.OS.SpatialGraph
