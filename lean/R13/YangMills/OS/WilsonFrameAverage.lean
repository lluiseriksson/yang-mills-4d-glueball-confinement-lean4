import YangMills.OS.WilsonPathCut

/-!
# Unrestricted boundary values at a Wilson reflection plane

A half-path test can depend on temporal links and need not be gauge invariant.
The first empty layer averages its boundary value over vertex gauges. This
orthogonal projection lets the physical transfer estimate control such tests
without changing the exponential rate.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonSlab
open scoped RealInnerProductSpace WilsonCylinder

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ}

def average (f : C(G.Links k, ℝ)) : G.invariant k :=
  ⟨⟨fun x => ∫ a, f (G.gauge a x) ∂vertexHaar G.V k,
    continuous_average (vertexHaar G.V k) (f := fun x a => f (G.gauge a x))
      (by unfold gauge; fun_prop)⟩,
    fun b x => by
      change (∫ a, f (G.gauge a (G.gauge b x)) ∂vertexHaar G.V k) = _
      simp_rw [G.gauge_mul]
      exact integral_mul_right_eq_self (fun a => f (G.gauge a x)) b⟩

abbrev vector (k : ℕ) [NeZero k] := state (G.μ k) (G.invariant k)

theorem average_inner (f : C(G.Links k, ℝ)) (g : G.invariant k) :
    ⟪G.vector k (G.average f), G.vector k g⟫ =
      ∫ x, f x * g.val x ∂G.μ k := by
  rw [vector, state_inner]
  simp only [average, ContinuousMap.coe_mk, ← integral_mul_const]
  rw [swap_average (G.μ k) (vertexHaar G.V k) (fun x a => f (G.gauge a x) * g.val x)
    (by unfold gauge; fun_prop)]
  have he (a : G.Frame k) :
      (∫ x, f (G.gauge a x) * g.val x ∂G.μ k) = ∫ x, f x * g.val x ∂G.μ k := by
    simpa only [show ∀ x, g.val (G.gauge a x) = g.val x from g.property a] using
      G.gauge_integral a (fun x => f x * g.val x)
  simp [he]

theorem average_sq (f : C(G.Links k, ℝ)) :
    ‖G.vector k (G.average f)‖^2 ≤ ∫ x, f x * f x ∂G.μ k := by
  let g := G.average f
  have h : ‖G.vector k g‖ ^ 2 = ⟪inc (G.μ k) f,inc (G.μ k) g.val⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_inc]
    exact G.average_inner f g
  have hs : ‖G.vector k g‖ ^ 2 ≤ ‖inc (G.μ k) f‖ * ‖G.vector k g‖ :=
    h.trans_le (real_inner_le_norm _ _)
  rw [← inner_inc,real_inner_self_eq_norm_sq]
  change ‖G.vector k g‖^2 ≤ _
  nlinarith [sq_nonneg (‖inc (G.μ k) f‖ - ‖G.vector k g‖)]

/-- One step summed over the shared temporal links. -/
def cross (hb : 0 ≤ β) (f : C(G.Links k, ℝ)) : G.invariant k :=
  (G.ground k hb).act (G.average f)

theorem cross_apply (hb : 0 ≤ β) (f : C(G.Links k, ℝ)) (x : G.Links k) :
    (G.cross hb f).val x = ∫ z, (G.ground k hb).eigenvalue⁻¹ *
      Real.exp (G.layerLog β x z) * f z.2 ∂(vertexHaar G.V k).prod (G.μ k) := by
  let R := G.ground k hb
  change step (G.μ k) R.normalized (G.average f).val x = _
  rw [step_apply, split_average (vertexHaar G.V k) (G.μ k)
    (fun a y => (G.ground k hb).eigenvalue⁻¹ * Real.exp (G.layerLog β x (a,y)) * f y)
    ((continuous_const.mul (G.layer_continuous β x).rexp).mul (f.continuous.comp continuous_snd))]
  haveI := WilsonSlab.colorInv k
  let F (a : G.Frame k) (y : G.Links k) := R.normalized (x,y) * f (G.gauge a y)
  have he (y : G.Links k) : R.normalized (x,y) * (G.average f).val y =
      ∫ a, F a y ∂vertexHaar G.V k := (integral_const_mul _ _).symm
  simp_rw [he]
  rw [swap_average (G.μ k) (vertexHaar G.V k) (fun y a => F a y)
        (by unfold F gauge; fun_prop),
    ← integral_inv_eq_self (fun a => ∫ y, F a y ∂G.μ k) (vertexHaar G.V k)]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [← G.gauge_integral a (F a⁻¹)]
  have hid (y : G.Links k) : G.gauge 1 y = y := by ext1; simp [gauge]
  simp only [F, G.gauge_mul, inv_mul_cancel, hid, R, Ground.normalized,
    ContinuousMap.smul_apply, smul_eq_mul, layerLog, G.wilson_frame]

theorem physical_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : H} {T : H →L[ℝ] H} (ht : VacuumTransfer T Ω)
    (hp : ∀ w, w ≠ 0 → 0 < ⟪w,T w⟫)
    (hg : ‖projectedTransfer T Ω‖ ≤ 1/2) (v : H) (n : ℕ) :
    0 ≤ connCorr T Ω v n ∧ connCorr T Ω v n ≤
      (‖v‖^2 - ⟪Ω,v⟫^2) * (1/2)^n := by
  let w := v - ⟪Ω,v⟫ • Ω
  have he (m : ℕ) : ⟪w,(T^m) w⟫ = connCorr T Ω v m := by
    unfold w connCorr
    rw [map_sub,map_smul,ht.pow_fix,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      ht.inner_vacuum_self,← ht.pow_symm m Ω v,ht.pow_fix,real_inner_comm Ω v]
    ring
  have hw : ‖w‖ ^ 2 = ‖v‖ ^ 2 - ⟪Ω,v⟫ ^ 2 := by
    simpa [connCorr,real_inner_self_eq_norm_sq] using he 0
  have ho : ⟪Ω,w⟫ = 0 := WilsonSlab.Cube.center_orthogonal ht v
  constructor
  · rw [← he]
    by_cases h : w = 0
    · simp [h]
    · exact (ht.strict_powers hp n w h).le
  · have h := le_of_abs_le (clustering_of_gap ht hg w n)
    rw [connCorr,ho,zero_pow (by decide : 2 ≠ 0),sub_zero,he,hw] at h
    exact h

end YangMills.OS.SpatialGraph
