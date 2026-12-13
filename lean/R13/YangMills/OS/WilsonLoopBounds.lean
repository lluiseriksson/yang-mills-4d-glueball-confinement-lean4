import YangMills.OS.WilsonBoundaryTests

/-!
# Upper estimates for a plaquette window

A one-link comparison applies to both the Perron density and a single
conditional time step. A second plaquette that misses the chosen link
can be held fixed in the spatial comparison.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder RealInnerProductSpace Fin.CommRing
set_option synthInstance.maxSize 4096
variable (G : SpatialGraph) {k N : ℕ} [NeZero k] [NeZero N] {β : ℝ}

theorem loop_upper [DecidableEq G.E] (e : G.E)
    (P : C(G.Links k,Color k)) (hp : ∀ g x, P (G.kick e g * x) = g * P x)
    (D : C(G.Links k,ℝ)) {c : ℝ} (hd : ∀ g x, D (G.kick e g * x) ≤ c * D x)
    (f : C(Color k,ℝ)) (hf : ∀ g, 0 ≤ f g) :
    (∫ x, D x * f (P x) ∂G.μ k) ≤
      c * (∫ g, f g ∂sunHaarProb k) * ∫ x, D x ∂G.μ k := by
  let F (g : Color k) (x : G.Links k) := c * D x * f (g * P x)
  let B (x : G.Links k) := D x * f (P x)
  have hc : Continuous (fun p : Color k × G.Links k => F p.1 p.2) := by unfold F; fun_prop
  have H (g : Color k) : (∫ x, B x ∂G.μ k) ≤ ∫ x, F g x ∂G.μ k := by
    rw [← integral_mul_left_eq_self B (G.kick e g)]
    refine integral_mono (test_integrable (by unfold B; fun_prop))
      (test_integrable (hc.comp (continuous_const.prodMk continuous_id))) ?_
    intro x
    unfold B F
    dsimp only
    rw [hp]
    exact mul_le_mul_of_nonneg_right (hd g x) (hf _)
  have h := integral_mono (μ := sunHaarProb k) (integrable_const _)
    (test_integrable (continuous_average (G.μ k) (f := F) hc)) H
  rw [integral_const,probReal_univ,one_smul,swap_average _ _ F hc] at h
  refine h.trans_eq ?_
  simp only [F,integral_const_mul,integral_mul_right_eq_self,integral_mul_const]
  ring

theorem step_upper [DecidableEq G.E] (hb : 0 ≤ β) {e : G.E} (hl : G.load e ≤ 49)
    (P : C(G.Links k,Color k)) (hp : ∀ g x, P (G.kick e g * x) = g * P x)
    (f : C(Color k,ℝ)) (hf : ∀ g, 0 ≤ f g) (x : G.Links k) :
    let R := G.ground k hb
    step (G.μ k) R.normalized (R.ψ.val * f.comp P) x ≤
      Real.exp (98*β)^2 * (∫ g, f g ∂sunHaarProb k) * R.ψ.val x := by
  intro R
  let D : C(G.Links k,ℝ) := ⟨fun y => R.normalized (x,y) * R.ψ.val y,by fun_prop⟩
  have hd (g : Color k) (y : G.Links k) :
      D (G.kick e g * y) ≤ Real.exp (98*β)^2 * D y := by
    let z := G.kick e g * y
    have hh (i : G.E) (hi : i ≠ e) : z i = y i := by simp [z,kick,hi]
    have hk : R.normalized (x,z) ≤ Real.exp (98*β) * R.normalized (x,y) := by
      rw [R.symmetric,R.symmetric x y]
      change R.eigenvalue⁻¹ * G.wilson k β (z,x) ≤ _ * (R.eigenvalue⁻¹ * G.wilson k β (y,x))
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (G.local_kernel hb hl hh x) (inv_nonneg.mpr R.scale_pos.le)
    refine (mul_le_mul hk (G.local_psi hb hl hh) (R.pos _).le
      (mul_nonneg (Real.exp_pos _).le (R.positive_entries _))).trans_eq ?_
    rw [mul_mul_mul_comm,← sq]
    rfl
  have ht : (∫ y, D y ∂G.μ k) = R.ψ.val x := by
    change (∫ y, R.normalized (x,y) * R.ψ.val y ∂G.μ k) = _
    rw [← step_apply,R.fixed,one_smul]
  have h := G.loop_upper e P hp D hd f hf
  rw [ht] at h
  rw [step_apply]
  simpa only [D,ContinuousMap.coe_mk,ContinuousMap.comp_apply,ContinuousMap.mul_apply,
    mul_assoc] using h

theorem amp_slice (hb : 0 ≤ β) (m : ℕ) (u : C(G.Links k,ℝ)) :
    G.amp hb m ⟨fun p => u p.1,by fun_prop⟩ = (G.ground k hb).ψ.val * u := by
  ext x
  rw [ContinuousMap.mul_apply,← G.ray_one hb m x]
  simp only [amp,rayIntegral,ContinuousMap.coe_mk,integral_mul_const,mul_one]

theorem Stationary.one_step {G : SpatialGraph} {hb : 0 ≤ β} {μ : ProbabilityMeasure (G.Paths k)}
    (h : G.Stationary hb μ) (u : C(G.Links k,ℝ)) (hu : u ∈ G.invariant k) :
    let R := G.ground k hb
    expect μ (fun w => u (w.1 0) * u (w.1 1)) =
      ∫ x, (R.ψ.val * u) x * step (G.μ k) R.normalized (R.ψ.val * u) x ∂G.μ k := by
  intro R
  let f : C(G.Rays k,ℝ) := ⟨fun p => u p.1,by fun_prop⟩
  let a := G.insert hb ⟨u,hu⟩
  have he (m) : G.rayVector hb m f = G.vector k a := by
    rw [rayVector,show G.amp hb m f = a.val from G.amp_slice hb m u,G.average_id]
  have H := h.windows 0 (0+1) (F := fun w => f (past w) * f (delay (0+1) (future w))) (by fun_prop)
  simp_rw [Nat.add_zero,amp_delayed,he] at H
  refine tendsto_nhds_unique H (tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_))
  dsimp only
  rw [show 0 + 1 = (1:ℕ) from rfl,pow_one,vector,transfer,Ground.transfer_state,state_inner]
  rfl

end YangMills.OS.SpatialGraph
