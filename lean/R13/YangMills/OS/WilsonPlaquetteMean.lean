import YangMills.OS.WilsonLinkTilt
import YangMills.OS.WilsonFrames

/-!
# Strict positivity for a unit Wilson loop

Write K for the sum of the six incident real plaquette traces.
Each has tilted mean zero. Thus E[K] = E[(1 - exp(-βK)) K] > 0
by local full support. Hypercubic symmetry identifies all six means.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo.Center

open MeasureTheory TwoSided Slice
open Finset hiding expect
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

private theorem weighted_incident (i : Axis) (z : Point) {G : Config k → ℝ} (hg : Continuous G)
    {c : ℝ} (h : ∀ d, d ≠ i → ∀ y, y = z ∨ y = z - basis d →
      expect μ (fun w => G w * faceScore w y i d) = c) :
    expect μ (fun w => G w * incidentAction i z w) = 6 * c := by
  let f (y : Point) (d : Axis) (w : Config k) := G w * faceScore w y i d
  have hc (y : Point) (d : Axis) (hd : d ∈ transverse i) : Continuous (f y d) := by
    unfold f
    simp_rw [square_score _ _ i d (mem_transverse.mp hd)]
    fun_prop
  simp only [expect,incidentAction,mul_sum,mul_add]
  change (∫ w, ∑ d ∈ transverse i, (f z d w + f (z - basis d) d w) ∂(μ : Measure _)) = _
  rw [integral_finset_sum (transverse i)
    (f := fun d w => f z d w + f (z - basis d) d w)
    (fun d hd => test_integrable ((hc z d hd).add (hc (z - basis d) d hd)))]
  trans ∑ _d ∈ transverse i, (c+c)
  · refine sum_congr rfl fun d hd => ?_
    rw [integral_add (test_integrable (hc z d hd)) (test_integrable (hc (z - basis d) d hd))]
    exact congrArg₂ (· + ·) (h d (mem_transverse.mp hd) _ (.inl rfl))
      (h d (mem_transverse.mp hd) _ (.inr rfl))
  · simp only [sum_const,card_transverse,nsmul_eq_mul,Nat.cast_ofNat]
    ring

theorem incident_tilt_zero (h : LocalLaw β μ) (hk : 2 ≤ k) (i : Axis) (z : Point) :
    expect μ (fun w => Real.exp (-(β * incidentAction i z w)) * incidentAction i z w) = 0 := by
  refine (weighted_incident i z (c := 0) (by fun_prop) ?_).trans (mul_zero _)
  intro d hd y hy
  have hn : rootOfUnity k ^ flux i {z} (square y i d) ≠ 1 := by
    rw [square_flux i d hd]
    rcases hy with rfl|rfl
    · simp [hit,basis_ne_zero d,rootOfUnity_ne_one k hk]
    · simp [hit,basis_ne_zero d,rootOfUnity_ne_one k hk]
  have hw := (wilsonWord k (square y i d)).continuous
  have he := tilt_zero h hw hn (fun w => word_twist i {z} w _)
  have e := congrArg Complex.re he
  rw [meanℂ_re μ (by fun_prop),Complex.zero_re] at e
  simp only [tilt,← Complex.ofReal_exp,Complex.re_ofReal_mul] at e
  simp_rw [square_score _ _ i d hd]
  exact e

theorem incident_local (i : Axis) (z : Point) :
    ∃ t : Finset Point, OnSites t (incidentAction (k := k) i z) := by
  let s (y : Point) (d : Axis) := footprint (square y i d)
  refine ⟨(transverse i).biUnion fun d => s z d ∪ s (z - basis d) d,?_⟩
  intro w v hw
  refine sum_congr rfl fun d hd => ?_
  have e (y : Point) (hy : y = z ∨ y = z - basis d) : faceScore w y i d = faceScore v y i d := by
    rw [square_score _ _ i d (mem_transverse.mp hd),square_score _ _ i d (mem_transverse.mp hd)]
    apply congrArg Complex.re
    refine word_local k _ w v fun x hx => hw x (mem_biUnion.mpr ⟨d,hd,?_⟩)
    rcases hy with rfl|rfl
    · exact mem_union_left _ hx
    · exact mem_union_right _ hx
  exact congrArg₂ (· + ·) (e _ (.inl rfl)) (e _ (.inr rfl))

theorem incident_one (i : Axis) (z : Point) : incidentAction i z (1 : Config k) = 6 := by
  have e (x : Point) (d : Axis) : linkAt (1 : Config k) x d = 1 := by cases d <;> rfl
  have h : traceProbe k 1 = 1 := by
    change (1 : Matrix (Fin k) (Fin k) ℂ).trace.re / k = 1
    simp [NeZero.ne k]
  have g (y : Point) (d : Axis) (hd : d ∈ transverse i) :
      faceScore (1 : Config k) y i d = 1 := by
    simp [faceScore,Ne.symm (mem_transverse.mp hd),e,h]
  calc
    _ = ∑ _d ∈ transverse i, ((1 : ℝ) + 1) :=
      sum_congr rfl fun d hd => congrArg₂ (· + ·) (g z d hd) (g _ d hd)
    _ = 6 := by norm_num

theorem incident_positive (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β) (i : Axis) (z : Point) :
    0 < expect μ (incidentAction i z) := by
  let K := incidentAction (k := k) i z
  let G (t : ℝ) := t - Real.exp (-(β * t)) * t
  have nn (t : ℝ) : 0 ≤ G t := by
    unfold G
    rw [← one_sub_mul]
    rcases le_total 0 t with ht|ht
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) ht
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by nlinarith))) ht
  have pos : G 6 ≠ 0 := by
    have e : Real.exp (-(β * 6)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    unfold G
    linarith
  obtain ⟨t,ht⟩ := incident_local (k := k) i z
  have hp := h.positive_local (F := fun w => G (K w)) (by unfold G K; fun_prop)
    (S := t) (fun w v hw => congrArg G (ht w v hw)) (fun w => nn _)
    (x := 1) (by dsimp only; rw [show K 1 = 6 from incident_one i z]; exact pos)
  have hz := incident_tilt_zero h.localLaw hk i z
  unfold G K expect at hp
  unfold expect at hz
  rw [integral_sub (test_integrable (continuous_incident i z))
    (test_integrable (by fun_prop)),hz,sub_zero] at hp
  exact hp

theorem square_mean (hs : Hypercubic μ) {i j d : Axis} (hij : i ≠ j) (hd : d ≠ i)
    (x y : Point) :
    meanℂ μ (wilsonWord k (square y i d)) = meanℂ μ (wilsonWord k (square x i j)) := by
  have move (r : Axis) (hr : i ≠ r) (z : Point) :
      meanℂ μ (wilsonWord k (square z i r)) = meanℂ μ (wilsonWord k (square 0 i j)) := by
    let f : LatticeFrame := ⟨z,Equiv.swap j r,∅⟩
    have e (u : Point) : mirrorPoint ∅ u = u := point_ext fun b => by simp
    have he : (square 0 i j).map f.letter = square z i r := by
      simp [square,f,LatticeFrame.letter,LatticeFrame.displacement,e,
        Equiv.swap_apply_of_ne_of_ne hij hr,add_comm]
    rw [← he,f.word_mean hs]
  exact (move d hd.symm y).trans (move j hij x).symm

theorem incident_mean (hs : Hypercubic μ) (x : Point) {i j : Axis} (hij : i ≠ j) :
    expect μ (incidentAction i x) = 6 * (meanℂ μ (wilsonWord k (square x i j))).re := by
  let c := (meanℂ μ (wilsonWord k (square x i j))).re
  have hmean (d : Axis) (hd : d ≠ i) (y : Point) :
      expect μ (fun w => (1 : ℝ) * faceScore w y i d) = c := by
    simp only [one_mul,square_score _ _ i d hd]
    rw [← meanℂ_re μ (wilsonWord k (square y i d)).continuous,square_mean hs hij hd x y]
  simpa only [one_mul] using weighted_incident (μ := μ) i x (G := fun _ => 1)
    continuous_const (c := c) (fun d hd y _ => hmean d hd y)

theorem square_positive (h : DLR β μ) (hs : Hypercubic μ) (hk : 2 ≤ k) (hb : 0 < β)
    (x : Point) {i j : Axis} (hij : i ≠ j) :
    0 < (meanℂ μ (wilsonWord k (square x i j))).re := by
  have hp := incident_positive h hk hb i x
  rw [incident_mean hs x hij] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

end YangMills.OS.SpatialGraph.Thermo.Center
