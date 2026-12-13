import YangMills.OS.WilsonLocalGram

/-!
# Gauge transformations on the reflection slice

A gauge transformation at the cut acts on spatial links and on the
outgoing temporal links. Its invariant tests have invariant amplitudes.
A test of the tail alone propagates through one unaveraged Wilson kernel,
with a bounded input after changing the upper frame.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonSlab TwoSided
open scoped RealInnerProductSpace WilsonCylinder
set_option synthInstance.maxSize 4096

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} (hb : 0 ≤ β)

omit [NeZero k] in
@[fun_prop] theorem continuous_prepend {X A : Type} [TopologicalSpace X] [TopologicalSpace A] :
    Continuous (fun p : (A × X) × (ℕ → A × X) => prepend p.1 p.2) := by
  apply continuous_pi
  rintro (_|i)
  · exact continuous_fst
  · exact (continuous_apply i).comp continuous_snd

def body (m : ℕ) (f : C(G.Rays k,ℝ)) (x : G.Links k) (a : G.Frame k) (y : G.Links k) :=
  G.rayIntegral hb m y (fun u => f (x,prepend (a,y) u))

@[fun_prop] theorem continuous_body (m : ℕ) (f : C(G.Rays k,ℝ)) :
    Continuous (fun z : G.Links k × G.Frame k × G.Links k =>
      G.body hb m f z.1 z.2.1 z.2.2) := by
  apply continuous_average _ (f := fun (z : G.Links k × G.Frame k × G.Links k) u =>
    G.weight hb m (z.2.2,u) * f (z.1,prepend (z.2.1,z.2.2) (pad u)))
  exact (by fun_prop : Continuous (fun p : (G.Links k × G.Frame k × G.Links k) × G.Layers k m =>
    G.weight hb m (p.1.2.2,p.2))).mul (f.continuous.comp (continuous_fst.fst.prodMk
      (continuous_prepend.comp (continuous_fst.snd.prodMk ((continuous_pad _).comp continuous_snd)))))

theorem amp_frame (m : ℕ) (f : C(G.Rays k,ℝ)) (x : G.Links k) :
    G.amp hb (m+1) f x = ∫ a, ∫ y,
      (G.ground k hb).normalized (x,G.gauge a y) * G.body hb m f x a y
        ∂G.μ k ∂vertexHaar G.V k := by
  have hc := (G.continuous_body hb m f).comp
    (continuous_const (y := x) |>.prodMk (continuous_id (X := G.Frame k × G.Links k)))
  refine (G.ray_succ hb m x (fun u => f (x,u)) (by fun_prop)).trans ?_
  simp only [layerLog,G.wilson_frame]
  exact split_average _ _ (fun a y =>
    (G.ground k hb).normalized (x,G.gauge a y) * G.body hb m f x a y)
    (Continuous.mul (by unfold gauge; fun_prop) hc)

def BoundaryFixed (f : C(G.Rays k,ℝ)) : Prop :=
  ∀ (b : G.Frame k) x a y u, f (G.gauge b x,prepend (b*a,y) u) = f (x,prepend (a,y) u)

theorem amp_fixed (m : ℕ) {f : C(G.Rays k,ℝ)} (hf : G.BoundaryFixed f) :
    G.amp hb (m+1) f ∈ G.invariant k := by
  intro b x
  rw [G.amp_frame,G.amp_frame,← integral_mul_left_eq_self
    (fun a => ∫ y, (G.ground k hb).normalized (G.gauge b x,G.gauge a y) *
      G.body hb m f (G.gauge b x) a y ∂G.μ k) b]
  have h (a : G.Frame k) (y : G.Links k) :
      (G.ground k hb).normalized (G.gauge b x,G.gauge (b*a) y) =
      (G.ground k hb).normalized (x,G.gauge a y) := by
    rw [← G.gauge_mul]
    exact congrArg ((G.ground k hb).eigenvalue⁻¹ * ·) (G.wilson_gauge β b x (G.gauge a y))
  simp only [h,body,hf b]

theorem ray_bound (m : ℕ) (y : G.Links k) (f : G.Tails k → ℝ)
    (hf : Continuous f) {B : ℝ} (h : ∀ u, |f u| ≤ B) :
    |G.rayIntegral hb m y f| ≤ B * (G.ground k hb).ψ.val y := by
  rw [← G.ray_one hb m y]
  unfold rayIntegral
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (test_integrable (by fun_prop)) (test_integrable (by fun_prop)) ?_)
  intro u
  have hw : 0 ≤ G.weight hb m (y,u) := by
    unfold weight
    exact mul_nonneg (by have := (G.ground k hb).scale_pos; positivity)
      ((G.ground k hb).pos _).le
  dsimp only
  rw [abs_mul,abs_of_nonneg hw,mul_one,mul_comm B]
  exact mul_le_mul_of_nonneg_left (h _) hw

theorem inc_bound (u : C(G.Links k,ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ y, |u y| ≤ B * (G.ground k hb).ψ.val y) :
    ‖inc (G.μ k) u‖ ≤ B := by
  apply le_of_sq_le_sq _ hB
  have hh (y) := pow_le_pow_left₀ (abs_nonneg _) (hu y) 2
  simp only [sq_abs,mul_pow] at hh
  have h := integral_mono (μ := G.μ k) (test_integrable (by fun_prop))
    (test_integrable (by fun_prop)) hh
  rw [integral_const_mul,G.slice_mass,mul_one] at h
  rw [← real_inner_self_eq_norm_sq,inner_inc]
  simpa only [sq] using h

theorem step_average (x : G.Links k) (D : G.Links k → G.Frame k → ℝ)
    (hc : Continuous (fun z : G.Links k × G.Frame k => D z.1 z.2)) :
    let ν := vertexHaar G.V k
    let R := G.ground k hb
    (∫ a, ∫ y, R.normalized (x,y) * D y a ∂G.μ k ∂ν) =
    ∫ y, R.normalized (x,y) * (∫ a, D y a ∂ν) ∂G.μ k := by
  intro ν R
  have hs : Continuous (fun p : G.Frame k × G.Links k => D p.2 p.1) :=
    hc.comp (continuous_snd.prodMk continuous_fst)
  have hk : Continuous (fun p : G.Frame k × G.Links k => R.normalized (x,p.2)) :=
    R.normalized.continuous.comp (continuous_const.prodMk continuous_snd)
  rw [swap_average ν (G.μ k) (fun a y => R.normalized (x,y) * D y a) (hk.mul hs)]
  simp only [integral_const_mul]

theorem amp_tail (m : ℕ) (u : C(G.Links k,ℝ)) (g : C(G.Tails k,ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ v, |g v| ≤ B) :
    ∃ d : C(G.Links k,ℝ), ‖inc (G.μ k) d‖ ≤ B ∧
      G.amp hb (m+1) ⟨fun p => u p.1 * g p.2, by fun_prop⟩ =
        u * step (G.μ k) (G.ground k hb).normalized d := by
  let R := G.ground k hb
  let ν := vertexHaar G.V k
  let t : C(G.Rays k,ℝ) := ⟨fun p => g p.2,by fun_prop⟩
  let D (y : G.Links k) (a : G.Frame k) := G.body hb m t 1 a (G.gauge a⁻¹ y)
  have hc : Continuous (fun z : G.Links k × G.Frame k => D z.1 z.2) :=
    (G.continuous_body hb m t).comp
      (continuous_const.prodMk (continuous_snd.prodMk (by fun_prop)))
  let d : C(G.Links k,ℝ) := ⟨fun y => ∫ a, D y a ∂ν,continuous_average ν hc⟩
  refine ⟨d,G.inc_bound hb d hB (fun y => ?_),?_⟩
  · have H (a : G.Frame k) : |D y a| ≤ B * R.ψ.val y := by
      refine (G.ray_bound hb m (G.gauge a⁻¹ y)
        (fun v => g (prepend (a,G.gauge a⁻¹ y) v))
        (g.continuous.comp (continuous_prepend.comp (continuous_const.prodMk continuous_id)))
        (fun _ => hg _)).trans_eq ?_
      rw [R.ψ.property a⁻¹ y]
    have h := integral_mono (μ := ν) (test_integrable
      ((hc.comp (continuous_const (y := y) |>.prodMk continuous_id)).abs))
      (integrable_const _) H
    exact (abs_integral_le_integral_abs).trans (by simpa using h)
  ext x
  rw [G.amp_frame,ContinuousMap.mul_apply,step_apply]
  have e (a : G.Frame k) :
      (∫ y, R.normalized (x,G.gauge a y) *
        G.body hb m ⟨fun p => u p.1 * g p.2,by fun_prop⟩ x a y ∂G.μ k) =
        u x * ∫ y, R.normalized (x,y) * D y a ∂G.μ k := by
    rw [← G.gauge_integral a (fun y => R.normalized (x,y) * D y a),← integral_const_mul]
    have hid (y : G.Links k) : G.gauge 1 y = y := by funext e; simp [gauge]
    simp only [D,G.gauge_mul, inv_mul_cancel,hid,body,rayIntegral,t,ContinuousMap.coe_mk]
    simp_rw [mul_left_comm (G.weight hb m _ ) (u x),integral_const_mul,
      mul_left_comm (R.normalized _) (u x)]
    exact integral_const_mul _ _
  refine (integral_congr_ae (Filter.Eventually.of_forall e)).trans ?_
  refine (integral_const_mul (μ := ν) (u x) (fun a =>
    ∫ y, R.normalized (x,y) * D y a ∂G.μ k)).trans ?_
  exact congrArg (fun r : ℝ => u x * r) (G.step_average hb x D hc)

end YangMills.OS.SpatialGraph
