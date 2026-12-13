import YangMills.OS.WilsonGraphTransfer
import YangMills.ClayCore.SchurDiagPhase

/-!
# Disjoint physical tests on any cyclic SU(k) graph

An edge outside the return path carries an arbitrary diagonal phase pair.
An affine rescaling of the loop trace therefore covers [0,1]. Localizing
in this coordinate gives an orthonormal sequence of nonnegative tests.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice
open scoped WilsonCylinder RealInnerProductSpace

variable {k : ℕ} [NeZero k]

/-- Rotate two colors in opposite directions and keep all others fixed. -/
theorem trace_interval (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ g : Color k, ((k : ℝ) * traceProbe k g - (k - 2 : ℝ)) / 2 = t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  let a := Real.arccos t
  let θ : Fin (m+2) → ℝ := Fin.cons a (Fin.cons (-a) (fun _ => 0))
  let g := ClayCore.diagPhaseSU θ (by simp [θ, Fin.sum_univ_succ])
  refine ⟨g, ?_⟩
  have he (r : ℝ) : (Complex.exp (Complex.I * (r : ℂ))).re = Real.cos r := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have h : Real.cos a = t := Real.cos_arccos (by linarith [ht.1]) ht.2
  have hn : (Complex.exp (-(Complex.I * (a : ℂ)))).re = t := by
    simpa only [Complex.ofReal_neg, mul_neg, Real.cos_neg, h] using he (-a)
  rw [traceProbe, mul_div_cancel₀ _ (by positivity)]
  simp [fundamentalObservable, g, ClayCore.diagPhaseMat, Fin.sum_univ_succ, θ, he,
    hn, h]
  ring

variable (G : SpatialGraph)

theorem loop_coordinate (hc : G.HasCycle) (hk : 2 ≤ k) :
    ∃ f : G.invariant k, Set.Icc (0 : ℝ) 1 ⊆ Set.range f.val := by
  classical
  obtain ⟨e,w,hw,he⟩ := hc
  let u := G.loopTrace k ((e,true)::w)
  have hu : u ∈ G.invariant k :=
    G.loop_invariant (u := G.src e) (by rw [Walk, IsWalk]; exact ⟨rfl,hw⟩)
  let r (z : ℝ) := ((k : ℝ) * z - (k - 2 : ℝ)) / 2
  refine ⟨⟨⟨fun x => r (u x), by unfold r; fun_prop⟩,
    fun a x => congrArg r (hu a x)⟩, ?_⟩
  intro t ht
  obtain ⟨g,hg⟩ := trace_interval hk ht
  let x : G.Links k := fun i => if e = i then g else 1
  have hx : G.hol x w = 1 := G.hol_trivial x w fun i hi =>
    if_neg (fun eq : e = i => he (eq ▸ hi))
  refine ⟨x, ?_⟩
  change r (traceProbe k (G.hol x ((e,true)::w))) = t
  rw [hol, hx, mul_one, show x e = g by simp [x]]
  exact hg

namespace Windows
variable {G}

def cut (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

theorem cut_strict : StrictMono cut := by
  intro i j hij
  unfold cut
  gcongr

def tent (n : ℕ) (x : ℝ) : ℝ := max 0 (min (x - cut n) (cut (n+1) - x))

variable (u : G.invariant k) (hu : Set.Icc (0 : ℝ) 1 ⊆ Set.range u.val)

omit [NeZero k] in
include hu in
theorem tent_nonzero (n : ℕ) : ∃ x : G.Links k, tent n (u.val x) ≠ 0 := by
  have h := cut_strict (Nat.lt_succ_self n)
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have hl : 0 ≤ cut n := by
    simpa [cut] using cut_strict.monotone (Nat.zero_le n)
  have hub : cut (n+1) ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨x,hx⟩ := hu (show r ∈ Set.Icc (0 : ℝ) 1 from ⟨hl.trans hr.le,hr'.le.trans hub⟩)
  refine ⟨x, ?_⟩
  rw [hx]
  exact (lt_max_of_lt_right (lt_min (sub_pos.mpr hr) (sub_pos.mpr hr'))).ne'

theorem tent_disjoint {i j : ℕ} (h : i ≠ j) (t : ℝ) : tent i t * tent j t = 0 := by
  have hm (n : ℕ) (hn : tent n t ≠ 0) : cut n < t ∧ t < cut (n+1) := by
    have hp : 0 < tent n t := lt_of_le_of_ne (le_max_left _ _) hn.symm
    simpa [tent] using hp
  by_contra hn
  obtain ⟨hi,hj⟩ := not_or.mp (mt mul_eq_zero.mpr hn)
  rcases h.lt_or_gt with h' | h'
  · exact (hm i hi).2.not_ge ((cut_strict.monotone h').trans (hm j hj).1.le)
  · exact (hm j hj).2.not_ge ((cut_strict.monotone h').trans (hm i hi).1.le)

def window (n : ℕ) : G.invariant k :=
  ⟨⟨fun x => tent n (u.val x), by unfold tent; fun_prop⟩,
    fun a x => congrArg (tent n) (u.property a x)⟩

abbrev vector (G : SpatialGraph) (k : ℕ) [NeZero k] := state (G.μ k) (G.invariant k)

include hu in
theorem window_norm_pos (n : ℕ) : 0 < ‖vector G k (window u n)‖ := by
  obtain ⟨x,hx⟩ := tent_nonzero u hu n
  let f := (window u n).val
  have hc := f.continuous.mul f.continuous
  have h : 0 < ⟪vector G k (window u n),vector G k (window u n)⟫ := by
    rw [vector, state_inner]
    exact integral_pos_of_integrable_nonneg_nonzero (x := x) hc (test_integrable hc)
      (fun y => mul_self_nonneg _) (mul_ne_zero hx hx)
  rw [real_inner_self_eq_norm_sq] at h
  exact lt_of_le_of_ne (norm_nonneg _) (fun e => by rw [← e] at h; simp at h)

def test (n : ℕ) : G.invariant k := ‖vector G k (window u n)‖⁻¹ • window u n

theorem test_nonneg (n : ℕ) (x : G.Links k) : 0 ≤ (test u n).val x :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (le_max_left _ _)

include hu in
theorem orthonormal_tests : Orthonormal ℝ (fun i => vector G k (test u i)) := by
  constructor
  · intro i
    change ‖vector G k (test u i)‖ = 1
    rw [test, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (window_norm_pos u hu i).ne']
  · intro i j h
    change ⟪vector G k (test u i), vector G k (test u j)⟫ = 0
    rw [vector, state_inner]
    have he (x : G.Links k) : (test u i).val x * (test u j).val x = 0 := by
      change (_ * tent i (u.val x)) * (_ * tent j (u.val x)) = (0 : ℝ)
      rw [mul_mul_mul_comm, tent_disjoint h, mul_zero]
    simp_rw [he]
    exact integral_zero _ _

end Windows

open Windows

/-- Bessel's inequality will be applied to the constant test, which need
not be the Perron vacuum for the dressed Wilson kernel. -/
def constant (k : ℕ) [NeZero k] : G.Hilbert k := vector G k ⟨1,G.invariant_one k⟩

theorem transfer_upper {β : ℝ} (hb : 0 ≤ β) (g : G.invariant k) (hg : ∀ x, 0 ≤ g.val x) :
    ⟪vector G k g,G.transfer k hb (vector G k g)⟫ ≤
      ‖(G.ground k hb).normalized‖ * ‖⟪vector G k g,G.constant k⟫‖ ^ 2 := by
  let f := g.val
  let R := G.ground k hb
  let K := R.normalized
  let μ := G.μ k
  have h (x : G.Links k) : step μ K f x ≤ ‖K‖ * ∫ y, f y ∂μ := by
    rw [step_apply, ← integral_const_mul]
    refine integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop))
      fun y => mul_le_mul_of_nonneg_right ?_ (hg y)
    exact (le_abs_self _).trans (K.norm_coe_le_norm _)
  rw [constant, vector, transfer, Ground.transfer_state, state_inner, state_inner]
  simp only [ContinuousMap.one_apply, mul_one, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∫ x, f x * (‖K‖ * ∫ y, f y ∂μ) ∂μ :=
      integral_mono (test_integrable (f.continuous.mul (step μ K f).continuous))
        (test_integrable (f.continuous.mul continuous_const)) fun x =>
          mul_le_mul_of_nonneg_left (h x) (hg x)
    _ = ‖K‖ * (∫ y, f y ∂μ)^2 := by rw [integral_mul_const]; ring

theorem orthonormal_nonneg (hc : G.HasCycle) (hk : 2 ≤ k) :
    ∃ f : ℕ → G.invariant k, Orthonormal ℝ (fun i => vector G k (f i)) ∧
      ∀ i x, 0 ≤ (f i).val x := by
  obtain ⟨u,hu⟩ := G.loop_coordinate hc hk
  exact ⟨test u, orthonormal_tests u hu, test_nonneg u⟩

theorem real_infinite (hc : G.HasCycle) (hk : 2 ≤ k) : ¬ FiniteDimensional ℝ (G.Hilbert k) := by
  intro hf
  obtain ⟨_,ho,_⟩ := G.orthonormal_nonneg hc hk
  exact Module.Finite.not_linearIndependent_of_infinite _ ho.linearIndependent

end YangMills.OS.SpatialGraph
