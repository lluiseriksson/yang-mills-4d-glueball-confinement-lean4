/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under the GNU Affero General Public License v3.0
as described in the file LICENSE.
Authors: Lluis Eriksson

M5 surgical formalization, Layer 4: holomorphic continuation of the OS transfer
semigroup, the unitary real-time group, and real-time vacuum matrix elements (0+1-dimensional; no fields, no Wightman reconstruction).
-/

import Mathlib
import YangMills.OS.OSSpectralGap

/-!
# Holomorphic semigroup, unitary time evolution and real-time vacuum functionals

## What this module proves

Everything is derived from an abstract `OSData` (Layer 2); `T(t) = osTransfer D t`
is its contractive self-adjoint transfer semigroup and `Ω = osVacuum D`.

* `osHolomorphicSemigroup D z = cfc (cpowKernelC z) (T 1)` — the operator
  `T(1)^z`, defined by the continuous functional calculus.  On the open right
  half-plane it is a contraction semigroup (`osHolomorphicSemigroup_add`,
  `osHolomorphicSemigroup_norm_le_one`), agrees with `T(t)` on the positive
  reals (`osHolomorphicSemigroup_eq_osTransfer`), fixes the vacuum, and is
  holomorphic **in operator norm** with an explicit derivative
  (`osHolomorphicSemigroup_hasDerivAt`, `osHolomorphicSemigroup_differentiableOn`).
* `osHolomorphicSemigroup_gap_of_bound`, `osHolomorphicSemigroup_gap` — a
  spectral-gap bound on the real semigroup is inherited on the whole open right
  half-plane.
* `osUnitaryGroup D t` — the strongly continuous one-parameter unitary group
  `T(1)^{it}`, built by isometric extension from the dense range of `T(1)`,
  with the group law, vacuum invariance, and the **Wick rotation**
  `S(ε + it) v → U(t) v` as `ε ↓ 0` (`osWickRotation`).
* `osRealTimeTwoPoint`, `osRealTimeTwoPointHol` — the real-time two-point function
  and its holomorphic continuation to the lower half-plane, with boundary value,
  Euclidean restriction and Gram positivity.
* `vacuumChainFunctional`, `vacuumChainFunctionalHol` — vacuum matrix elements
  for `n + 1` supplied bounded operators. The `n` time differences vary jointly
  over a product of right half-planes. The boundary theorem uses one common
  positive regulator tending to zero.
* `os_time_translation_reconstruction_of_expClustering` — the assembly of Layers 1–4
  into the single proposition `OSTimeEvolutionGapPackage D m`, from `OSData` plus
  `OSExpClustering D m`.
* `twoLevelData_timeEvolutionGapPackage`, `twoLevelData_projected_norm_eq`,
  `twoLevelData_osUnitaryGroup_ne_refl` — a concrete instance in which every
  hypothesis is discharged, the gap bound is an equality, and the real-time
  evolution is not the identity.

## What this module does NOT prove

This is abstract functional analysis of **time translations only**.  There are
no quantum fields, no spatial translations, no locality, no Lorentz or Poincaré
covariance, no spectrum condition beyond positivity of the generator, and hence
no verification of the Wightman axioms.  Nothing here constructs Yang–Mills
Schwinger functions or verifies any `OSData` hypothesis for them: reflection
positivity, the growth bound, continuity (and clustering, where used) are
carried as hypotheses.  No continuum limit.  M4/M5/Clay remain OPEN.

The expected axiom list is `[propext, Classical.choice, Quot.sound]`.
-/

namespace YangMills.OS

open scoped InnerProductSpace ComplexConjugate ComplexOrder
open Filter Topology

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A]

-- Instance search through the completion `OSHilbert` is slow but terminates.
set_option synthInstance.maxHeartbeats 400000

/-! ## The kernels -/

/-- The kernel `w ↦ (Re w)^z` on the positive real axis, cut off to `0` on
`Re w ≤ 0`. -/
noncomputable def cpowKernelC (z : ℂ) (w : ℂ) : ℂ :=
  if w.re ≤ 0 then 0 else (w.re : ℂ) ^ z

/-- The `z`-derivative of `cpowKernelC`: `w ↦ (Re w)^z · log (Re w)`. -/
noncomputable def cpowLogKernelC (z : ℂ) (w : ℂ) : ℂ :=
  if w.re ≤ 0 then 0 else (w.re : ℂ) ^ z * Complex.log (w.re : ℂ)

theorem cpowKernelC_eq_max {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    cpowKernelC z w = ((max w.re 0 : ℝ) : ℂ) ^ z := by
  unfold cpowKernelC
  split_ifs with h
  · rw [max_eq_right h, Complex.ofReal_zero, Complex.zero_cpow hz]
  · rw [max_eq_left (le_of_not_ge h)]

theorem cpowKernelC_continuous {z : ℂ} (hz : 0 < z.re) : Continuous (cpowKernelC z) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have h : cpowKernelC z = (fun x : ℝ => (x : ℂ) ^ z) ∘ (fun w : ℂ => max w.re 0) := by
    funext w
    exact cpowKernelC_eq_max hz0 w
  rw [h]
  exact (Complex.continuous_ofReal_cpow_const hz).comp (Complex.continuous_re.max continuous_const)

theorem cpowKernelC_conj (z w : ℂ) : star (cpowKernelC z w) = cpowKernelC (conj z) w := by
  unfold cpowKernelC
  split_ifs with h
  · simp
  · have harg : ((w.re : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (le_of_not_ge h)]
      exact Real.pi_pos.ne
    rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
    rfl

theorem cpowLogKernelC_continuous {z : ℂ} (hz : 0 < z.re) : Continuous (cpowLogKernelC z) := by
  set a : ℝ := z.re with ha
  have ha2 : 0 < a / 2 := by positivity
  have hne : z - ((a / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
    rw [← ha] at this
    linarith
  have hre : 0 < (z - ((a / 2 : ℝ) : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    rw [← ha]
    linarith
  have hrep : cpowLogKernelC z = fun w : ℂ =>
      ((max w.re 0 : ℝ) : ℂ) ^ (z - ((a / 2 : ℝ) : ℂ)) *
        (((2 / a) * ((max w.re 0) ^ (a / 2) * Real.log ((max w.re 0) ^ (a / 2))) : ℝ) : ℂ) := by
    funext w
    unfold cpowLogKernelC
    split_ifs with h
    · rw [max_eq_right h, Complex.ofReal_zero, Complex.zero_cpow hne, zero_mul]
    · have hpos : 0 < w.re := not_le.mp h
      rw [max_eq_left hpos.le]
      have hx0 : (w.re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have e1 : (w.re : ℂ) ^ z
          = (w.re : ℂ) ^ (z - ((a / 2 : ℝ) : ℂ)) * (((w.re) ^ (a / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hpos.le, ← Complex.cpow_add _ _ hx0, sub_add_cancel]
      rw [e1, Real.log_rpow hpos, ← Complex.ofReal_log hpos.le]
      push_cast
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
      field_simp
  rw [hrep]
  have hmax : Continuous fun w : ℂ => max w.re 0 := Complex.continuous_re.max continuous_const
  have h1 : Continuous fun w : ℂ => ((max w.re 0 : ℝ) : ℂ) ^ (z - ((a / 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal_cpow_const hre).comp hmax
  have hy : Continuous fun w : ℂ => (max w.re 0) ^ (a / 2) :=
    (Real.continuous_rpow_const ha2.le).comp hmax
  have h2 : Continuous fun w : ℂ =>
      (max w.re 0) ^ (a / 2) * Real.log ((max w.re 0) ^ (a / 2)) :=
    Real.continuous_mul_log.comp hy
  exact h1.mul (Complex.continuous_ofReal.comp (continuous_const.mul h2))

/-- The pointwise second-order Taylor estimate for `z ↦ x^z`, uniform in
`x ∈ (0, 1]`. -/
theorem cpow_taylor_bound {z h : ℂ} (hz : 0 < z.re) (hh : ‖h‖ ≤ z.re / 2) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖(x : ℂ) ^ (z + h) - (x : ℂ) ^ z - h * ((x : ℂ) ^ z * Complex.log (x : ℂ))‖
      ≤ 8 / z.re ^ 2 * ‖h‖ ^ 2 := by
  set a : ℝ := z.re with ha
  set L : ℝ := Real.log x with hL
  have hL0 : L ≤ 0 := Real.log_nonpos hx0.le hx1
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hlog : Complex.log (x : ℂ) = (L : ℂ) := (Complex.ofReal_log hx0.le).symm
  have hxh : (x : ℂ) ^ h = Complex.exp (h * L) := by
    rw [Complex.cpow_def_of_ne_zero hxne, hlog, mul_comm]
  have e : (x : ℂ) ^ (z + h) - (x : ℂ) ^ z - h * ((x : ℂ) ^ z * Complex.log (x : ℂ))
      = (x : ℂ) ^ z * (Complex.exp (h * L) - 1 - h * L) := by
    rw [Complex.cpow_add _ _ hxne, hlog, hxh]
    ring
  rw [e, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← ha]
  have h1 : ‖Complex.exp (h * L) - 1 - h * L‖ ≤ ‖h * L‖ ^ 2 * Real.exp ‖h * (L : ℂ)‖ := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (h * L) 2
    have hs : ∑ m ∈ Finset.range 2, (h * (L : ℂ)) ^ m / (m.factorial : ℂ) = 1 + h * L := by
      simp [Finset.sum_range_succ]
    rw [hs] at this
    rwa [sub_sub]
  set u : ℝ := -L with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hnorm : ‖h * (L : ℂ)‖ = ‖h‖ * u := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hL0]
  rw [hnorm] at h1
  have hxa : x ^ a = Real.exp (-(a * u)) := by
    rw [Real.rpow_def_of_pos hx0, ← hL, hu]
    congr 1
    ring
  have hexp : Real.exp (‖h‖ * u) ≤ Real.exp (a / 2 * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh hu0)
  have hkey : u ^ 2 * Real.exp (-(a / 2 * u)) ≤ 8 / a ^ 2 := by
    have hy0 : 0 ≤ a / 2 * u := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hy0
    have hsq : (a / 2 * u) ^ 2 = u ^ 2 * a ^ 2 / 4 := by ring
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [hsq] at hq
    linarith
  calc x ^ a * ‖Complex.exp (h * L) - 1 - h * L‖
      ≤ Real.exp (-(a * u)) * ((‖h‖ * u) ^ 2 * Real.exp (a / 2 * u)) := by
        rw [hxa]
        exact mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (Real.exp_pos _).le
    _ = (u ^ 2 * Real.exp (-(a / 2 * u))) * ‖h‖ ^ 2 := by
        have : Real.exp (-(a * u)) * Real.exp (a / 2 * u) = Real.exp (-(a / 2 * u)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp (-(a * u)) * ((‖h‖ * u) ^ 2 * Real.exp (a / 2 * u))
            = (Real.exp (-(a * u)) * Real.exp (a / 2 * u)) * (u ^ 2 * ‖h‖ ^ 2) := by ring
          _ = _ := by rw [this]; ring
    _ ≤ 8 / a ^ 2 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hkey (by positivity)

/-! ## The spectrum of `T(1)` -/

variable (D : OSData A)

/-- The spectrum of `T(1)` lies in `[0, 1] ⊆ ℝ`. -/
theorem osTransfer_one_spectrum {w : ℂ} (hw : w ∈ spectrum ℂ (osTransfer D 1)) :
    w = (w.re : ℂ) ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by
  haveI := osHilbert_nontrivial D
  have hre : w = (w.re : ℂ) := (osTransfer_isSelfAdjoint D 1).mem_spectrum_eq_re hw
  have hR : (0 : ℂ) ≤ w := spectrum_nonneg_of_nonneg (osTransfer_nonneg D 1) hw
  have h1 : ‖w‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hw).trans (osTransfer_norm_le_one D 1)
  exact ⟨hre, (Complex.nonneg_iff.mp hR).1, (Complex.re_le_norm w).trans h1⟩

/-! ## The holomorphic semigroup -/

/-- **The holomorphic semigroup** `S(z) = T(1)^z`, by continuous functional
calculus on the positive self-adjoint contraction `T(1)`. -/
noncomputable def osHolomorphicSemigroup (z : ℂ) : OSHilbert D.B →L[ℂ] OSHilbert D.B :=
  cfc (cpowKernelC z) (osTransfer D 1)

theorem osHolomorphicSemigroup_add {z₁ z₂ : ℂ} (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re) :
    osHolomorphicSemigroup D (z₁ + z₂)
      = osHolomorphicSemigroup D z₁ * osHolomorphicSemigroup D z₂ := by
  unfold osHolomorphicSemigroup
  rw [← cfc_mul _ _ _ (cpowKernelC_continuous h₁).continuousOn
    (cpowKernelC_continuous h₂).continuousOn]
  refine cfc_congr fun w _ => ?_
  simp only [cpowKernelC]
  split_ifs with h
  · simp
  · rw [Complex.cpow_add _ _ (by exact_mod_cast (not_le.mp h).ne')]

theorem osHolomorphicSemigroup_add_apply {z₁ z₂ : ℂ} (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re)
    (v : OSHilbert D.B) :
    osHolomorphicSemigroup D (z₁ + z₂) v
      = osHolomorphicSemigroup D z₁ (osHolomorphicSemigroup D z₂ v) := by
  rw [osHolomorphicSemigroup_add D h₁ h₂]
  rfl

theorem osHolomorphicSemigroup_norm_le_one {z : ℂ} (hz : 0 < z.re) :
    ‖osHolomorphicSemigroup D z‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun w hw => ?_
  obtain ⟨-, h0, h1⟩ := osTransfer_one_spectrum D hw
  unfold cpowKernelC
  split_ifs with h
  · simp
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos (not_le.mp h)]
    exact Real.rpow_le_one h0 h1 hz.le

theorem norm_osHolomorphicSemigroup_apply_le {z : ℂ} (hz : 0 < z.re) (v : OSHilbert D.B) :
    ‖osHolomorphicSemigroup D z v‖ ≤ ‖v‖ := by
  have := (osHolomorphicSemigroup D z).le_opNorm v
  have h1 := mul_le_mul_of_nonneg_right (osHolomorphicSemigroup_norm_le_one D hz) (norm_nonneg v)
  linarith

/-- `star S(z) = S(z̄)`. -/
theorem osHolomorphicSemigroup_star (z : ℂ) :
    star (osHolomorphicSemigroup D z) = osHolomorphicSemigroup D (conj z) := by
  unfold osHolomorphicSemigroup
  rw [← cfc_star]
  exact cfc_congr fun w _ => cpowKernelC_conj z w

theorem osHolomorphicSemigroup_one : osHolomorphicSemigroup D 1 = osTransfer D 1 := by
  unfold osHolomorphicSemigroup
  have h : cfc (cpowKernelC 1) (osTransfer D 1) = cfc (fun w : ℂ => w) (osTransfer D 1) := by
    refine cfc_congr fun w hw => ?_
    obtain ⟨hre, h0, -⟩ := osTransfer_one_spectrum D hw
    simp only [cpowKernelC]
    split_ifs with h
    · have : w.re = 0 := le_antisymm h h0
      rw [hre, this]
      simp
    · rw [Complex.cpow_one]
      exact hre.symm
  rw [h]
  exact cfc_id' ℂ _ (osTransfer_isSelfAdjoint D 1).isStarNormal

/-- The operator-norm second-order Taylor estimate for `S`. -/
theorem osHolomorphicSemigroup_taylor {z h : ℂ} (hz : 0 < z.re) (hh : ‖h‖ ≤ z.re / 2) :
    ‖osHolomorphicSemigroup D (z + h) - osHolomorphicSemigroup D z
        - h • cfc (cpowLogKernelC z) (osTransfer D 1)‖ ≤ 8 / z.re ^ 2 * ‖h‖ ^ 2 := by
  have hzh : 0 < (z + h).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm h)).1
    rw [Complex.add_re]
    linarith
  unfold osHolomorphicSemigroup
  rw [← cfc_smul h _ _ (cpowLogKernelC_continuous hz).continuousOn,
    ← cfc_sub _ _ _ (cpowKernelC_continuous hzh).continuousOn
      (cpowKernelC_continuous hz).continuousOn,
    ← cfc_sub _ _ _ ((cpowKernelC_continuous hzh).sub (cpowKernelC_continuous hz)).continuousOn
      ((cpowLogKernelC_continuous hz).const_smul h).continuousOn]
  refine norm_cfc_le (by positivity) fun w hw => ?_
  obtain ⟨-, -, h1⟩ := osTransfer_one_spectrum D hw
  simp only [cpowKernelC, cpowLogKernelC, smul_eq_mul]
  split_ifs with hle
  · simp only [sub_self, mul_zero, norm_zero]
    positivity
  · exact cpow_taylor_bound hz hh (not_le.mp hle) h1

/-- **Operator-norm holomorphy with explicit derivative**:
`S'(z) = cfc (w ↦ w^z log w) (T 1)`. -/
theorem osHolomorphicSemigroup_hasDerivAt {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (osHolomorphicSemigroup D) (cfc (cpowLogKernelC z) (osTransfer D 1)) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := 8 / z.re ^ 2 with hK
  have hKpos : 0 < K := by positivity
  have hev : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ < min (z.re / 2) (c / K) := by
    have ht : Tendsto (fun h : ℂ => ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm (E := ℂ)).tendsto 0
    exact ht.eventually (Iio_mem_nhds (lt_min (by positivity) (by positivity)))
  filter_upwards [hev] with h hh
  have h1 := osHolomorphicSemigroup_taylor D hz (hh.trans_le (min_le_left _ _)).le
  have h2 : K * ‖h‖ ≤ c := by
    have := (hh.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hKpos] at this
    linarith
  calc _ ≤ K * ‖h‖ ^ 2 := h1
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **Operator-norm holomorphy** of `S` on the open right half-plane. -/
theorem osHolomorphicSemigroup_differentiableOn :
    DifferentiableOn ℂ (osHolomorphicSemigroup D) {z : ℂ | 0 < z.re} := fun _ hz =>
  (osHolomorphicSemigroup_hasDerivAt D hz).differentiableAt.differentiableWithinAt

theorem osHolomorphicSemigroup_continuousAt {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (osHolomorphicSemigroup D) z :=
  (osHolomorphicSemigroup_hasDerivAt D hz).continuousAt

theorem osHolomorphicSemigroup_apply_differentiableOn (v : OSHilbert D.B) :
    DifferentiableOn ℂ (fun z => osHolomorphicSemigroup D z v) {z : ℂ | 0 < z.re} :=
  (osHolomorphicSemigroup_differentiableOn D).clm_apply (differentiableOn_const v)

/-! ## Agreement with the transfer semigroup on the positive reals -/

/-- `S(t) ≥ 0` for real `t > 0`. -/
theorem osHolomorphicSemigroup_ofReal_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ osHolomorphicSemigroup D (t : ℂ) := by
  have h2 : 0 < (((t / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h : osHolomorphicSemigroup D (t : ℂ)
      = star (osHolomorphicSemigroup D ((t / 2 : ℝ) : ℂ))
        * osHolomorphicSemigroup D ((t / 2 : ℝ) : ℂ) := by
    rw [osHolomorphicSemigroup_star, Complex.conj_ofReal, ← osHolomorphicSemigroup_add D h2 h2]
    congr 1
    push_cast
    ring
  rw [h]
  exact star_mul_self_nonneg _

private theorem osHol_eq_one : osHolomorphicSemigroup D (((1 : NNReal) : ℝ) : ℂ)
    = osTransfer D 1 := by
  simpa using osHolomorphicSemigroup_one D

private theorem osHol_eq_half {u : NNReal} (hu : 0 < u)
    (h : osHolomorphicSemigroup D ((u : ℝ) : ℂ) = osTransfer D u) :
    osHolomorphicSemigroup D (((u / 2 : NNReal) : ℝ) : ℂ) = osTransfer D (u / 2) := by
  have hu2 : (0 : ℝ) < ((u / 2 : NNReal) : ℝ) := by
    have : (0 : NNReal) < u / 2 := by positivity
    exact_mod_cast this
  have hre : 0 < ((((u / 2 : NNReal) : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; exact hu2
  have hS := osHolomorphicSemigroup_ofReal_nonneg D hu2
  have hT := osTransfer_nonneg D (u / 2)
  have hsq : osHolomorphicSemigroup D (((u / 2 : NNReal) : ℝ) : ℂ)
        * osHolomorphicSemigroup D (((u / 2 : NNReal) : ℝ) : ℂ)
      = osTransfer D (u / 2) * osTransfer D (u / 2) := by
    rw [← osHolomorphicSemigroup_add D hre hre, ← osTransfer_add_mul, add_halves, ← h]
    congr 1
    push_cast
    ring
  rw [← CFC.sqrt_mul_self _ hS, hsq, CFC.sqrt_mul_self _ hT]

private theorem osHol_eq_add {u v : NNReal} (hu : 0 < u) (hv : 0 < v)
    (h₁ : osHolomorphicSemigroup D ((u : ℝ) : ℂ) = osTransfer D u)
    (h₂ : osHolomorphicSemigroup D ((v : ℝ) : ℂ) = osTransfer D v) :
    osHolomorphicSemigroup D (((u + v : NNReal) : ℝ) : ℂ) = osTransfer D (u + v) := by
  have hu' : 0 < (((u : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; exact_mod_cast hu
  have hv' : 0 < (((v : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; exact_mod_cast hv
  rw [osTransfer_add_mul, ← h₁, ← h₂, ← osHolomorphicSemigroup_add D hu' hv']
  congr 1
  push_cast
  ring

private theorem osHol_eq_dyadic (n : ℕ) :
    osHolomorphicSemigroup D ((((2 ^ n)⁻¹ : NNReal) : ℝ) : ℂ) = osTransfer D (2 ^ n)⁻¹ := by
  induction n with
  | zero => simpa using osHolomorphicSemigroup_one D
  | succ n ih =>
      have h := osHol_eq_half D (by positivity) ih
      have e : ((2 ^ n)⁻¹ : NNReal) / 2 = (2 ^ (n + 1))⁻¹ := by
        rw [pow_succ, mul_inv, div_eq_mul_inv]
      rwa [e] at h

private theorem osHol_eq_dyadic_mul (n k : ℕ) :
    osHolomorphicSemigroup D ((((k + 1) • (2 ^ n)⁻¹ : NNReal) : ℝ) : ℂ)
      = osTransfer D ((k + 1) • (2 ^ n)⁻¹) := by
  induction k with
  | zero => simpa using osHol_eq_dyadic D n
  | succ k ih =>
      rw [succ_nsmul]
      exact osHol_eq_add D (by positivity) (by positivity) ih (osHol_eq_dyadic D n)

/-- **`S(t) = T(t)` for real `t > 0`**: dyadic rationals via uniqueness of
positive square roots, then density and continuity. -/
theorem osHolomorphicSemigroup_eq_osTransfer (t : ℝ) (ht : 0 < t) :
    osHolomorphicSemigroup D (t : ℂ) = osTransfer D t.toNNReal := by
  set q : ℕ → NNReal := fun j => (⌊t * 2 ^ j⌋₊ + 1) • (2 ^ j)⁻¹ with hq
  have hqcoe : ∀ j, ((q j : NNReal) : ℝ) = ((⌊t * 2 ^ j⌋₊ : ℝ) + 1) / 2 ^ j := by
    intro j
    simp only [hq]
    push_cast
    rw [nsmul_eq_mul]
    push_cast
    rw [div_eq_mul_inv]
  have hlow : ∀ j, t ≤ (q j : ℝ) := by
    intro j
    rw [hqcoe, le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hupp : ∀ j, (q j : ℝ) ≤ t + (1 / 2) ^ j := by
    intro j
    rw [hqcoe, div_le_iff₀ (by positivity)]
    have h1 : (⌊t * 2 ^ j⌋₊ : ℝ) ≤ t * 2 ^ j := Nat.floor_le (by positivity)
    have h2 : ((1 : ℝ) / 2) ^ j * 2 ^ j = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith
  have hqt : Tendsto (fun j => (q j : ℝ)) atTop (𝓝 t) := by
    have hu : Tendsto (fun j : ℕ => t + ((1 : ℝ) / 2) ^ j) atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu hlow hupp
  have hqN : Tendsto q atTop (𝓝 t.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal t ht.le]
    exact hqt
  have htre : 0 < ((t : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact ht
  have hS : Tendsto (fun j => osHolomorphicSemigroup D (((q j : NNReal) : ℝ) : ℂ)) atTop
      (𝓝 (osHolomorphicSemigroup D (t : ℂ))) :=
    ((osHolomorphicSemigroup_continuousAt D htre).tendsto.comp
      (Complex.continuous_ofReal.tendsto t)).comp hqt
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : Tendsto (fun j => osHolomorphicSemigroup D (((q j : NNReal) : ℝ) : ℂ) v) atTop
      (𝓝 (osHolomorphicSemigroup D (t : ℂ) v)) :=
    ((ContinuousLinearMap.apply ℂ (OSHilbert D.B) v).continuous.tendsto _).comp hS
  have h2 : Tendsto (fun j => osHolomorphicSemigroup D (((q j : NNReal) : ℝ) : ℂ) v) atTop
      (𝓝 (osTransfer D t.toNNReal v)) := by
    have := ((osTransfer_strong_continuous D v).tendsto t.toNNReal).comp hqN
    refine this.congr fun j => ?_
    simp only [Function.comp_apply, hq]
    rw [osHol_eq_dyadic_mul D j ⌊t * 2 ^ j⌋₊]
  exact tendsto_nhds_unique h1 h2

theorem osHolomorphicSemigroup_ofNNReal {t : NNReal} (ht : 0 < t) :
    osHolomorphicSemigroup D ((t : ℝ) : ℂ) = osTransfer D t := by
  rw [osHolomorphicSemigroup_eq_osTransfer D (t : ℝ) (by exact_mod_cast ht), Real.toNNReal_coe]

/-! ## The identity theorem on the right half-plane -/

/-- Two functions holomorphic on the open right half-plane that agree on the
positive real axis agree on the whole half-plane. -/
theorem eqOn_rightHalfPlane_of_eq_on_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f g : ℂ → E}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ t : ℝ, 0 < t → f (t : ℂ) = g (t : ℂ)) :
    Set.EqOn f g {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    have ht : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        have := (Complex.continuous_ofReal.tendsto 1).comp h0
        rw [Complex.ofReal_one] at this
        exact this
      · refine Eventually.of_forall fun n => ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hEq
        have h1 : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast hEq
        have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact ht.frequently (Frequently.of_forall fun n => h _ (by positivity))
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hopen)
    hconn (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}) hfreq

/-- The vacuum is fixed by the holomorphic semigroup. -/
theorem osHolomorphicSemigroup_vac {z : ℂ} (hz : 0 < z.re) :
    osHolomorphicSemigroup D z (osVacuum D) = osVacuum D := by
  refine eqOn_rightHalfPlane_of_eq_on_pos
    (osHolomorphicSemigroup_apply_differentiableOn D (osVacuum D))
    (differentiableOn_const (osVacuum D)) (fun t ht => ?_) hz
  rw [osHolomorphicSemigroup_eq_osTransfer D t ht, osTransfer_vac]

/-- Eigenvectors of the real semigroup are eigenvectors of the holomorphic one,
with the analytically continued eigenvalue. -/
theorem osHolomorphicSemigroup_eigen {μ : ℝ} {v : OSHilbert D.B}
    (hv : ∀ t : NNReal, osTransfer D t v = ((Real.exp (-(μ * (t : ℝ))) : ℝ) : ℂ) • v)
    {z : ℂ} (hz : 0 < z.re) :
    osHolomorphicSemigroup D z v = Complex.exp (-(μ : ℂ) * z) • v := by
  have hg : Differentiable ℂ fun z : ℂ => Complex.exp (-(μ : ℂ) * z) • v := by fun_prop
  refine eqOn_rightHalfPlane_of_eq_on_pos
    (osHolomorphicSemigroup_apply_differentiableOn D v) hg.differentiableOn (fun t ht => ?_) hz
  rw [osHolomorphicSemigroup_eq_osTransfer D t ht, hv, Real.coe_toNNReal t ht.le]
  congr 1
  push_cast
  ring_nf

/-- `⟪Ω, S(z) v⟫ = ⟪Ω, v⟫`. -/
theorem inner_vac_osHolomorphicSemigroup {z : ℂ} (hz : 0 < z.re) (v : OSHilbert D.B) :
    ⟪osVacuum D, osHolomorphicSemigroup D z v⟫_ℂ = ⟪osVacuum D, v⟫_ℂ := by
  have hz' : 0 < (conj z).re := by rw [Complex.conj_re]; exact hz
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    osHolomorphicSemigroup_star, osHolomorphicSemigroup_vac D hz']

theorem vacuumProjectionC_mul_osHolomorphicSemigroup {z : ℂ} (hz : 0 < z.re) :
    vacuumProjectionC (osVacuum D) * osHolomorphicSemigroup D z
      = vacuumProjectionC (osVacuum D) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.mul_apply, vacuumProjectionC_apply, vacuumProjectionC_apply,
    inner_vac_osHolomorphicSemigroup D hz]

theorem osHolomorphicSemigroup_mul_vacuumProjectionC {z : ℂ} (hz : 0 < z.re) :
    osHolomorphicSemigroup D z * vacuumProjectionC (osVacuum D)
      = vacuumProjectionC (osVacuum D) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.mul_apply, vacuumProjectionC_apply, map_smul,
    osHolomorphicSemigroup_vac D hz]

/-- **Gap inheritance on the open right half-plane**, from a gap bound on the
real semigroup. -/
theorem osHolomorphicSemigroup_gap_of_bound {m : ℝ}
    (hgap : ∀ t : NNReal,
      ‖projectedTransferC (osTransfer D t) (osVacuum D)‖ ≤ Real.exp (-m * (t : ℝ)))
    {z : ℂ} (hz : 0 < z.re) :
    ‖osHolomorphicSemigroup D z - vacuumProjectionC (osVacuum D)‖ ≤ Real.exp (-m * z.re) := by
  have hstep : ∀ x : ℝ, x ∈ Set.Ioo 0 z.re →
      ‖osHolomorphicSemigroup D z - vacuumProjectionC (osVacuum D)‖ ≤ Real.exp (-m * x) := by
    intro x hx
    have hx' : 0 < ((x : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hx.1
    have hzx : 0 < (z - (x : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re]; linarith [hx.2]
    have hfac : osHolomorphicSemigroup D z - vacuumProjectionC (osVacuum D)
        = projectedTransferC (osTransfer D x.toNNReal) (osVacuum D)
          * osHolomorphicSemigroup D (z - (x : ℂ)) := by
      rw [projectedTransferC, sub_mul, vacuumProjectionC_mul_osHolomorphicSemigroup D hzx,
        ← osHolomorphicSemigroup_eq_osTransfer D x hx.1, ← osHolomorphicSemigroup_add D hx' hzx]
      congr 2
      ring
    rw [hfac]
    calc _ ≤ ‖projectedTransferC (osTransfer D x.toNNReal) (osVacuum D)‖
          * ‖osHolomorphicSemigroup D (z - (x : ℂ))‖ := norm_mul_le _ _
      _ ≤ Real.exp (-m * x) * 1 := by
          have h1 := hgap x.toNNReal
          rw [Real.coe_toNNReal x hx.1.le] at h1
          exact mul_le_mul h1 (osHolomorphicSemigroup_norm_le_one D hzx) (norm_nonneg _)
            (Real.exp_pos _).le
      _ = Real.exp (-m * x) := mul_one _
  have hcont : Tendsto (fun x : ℝ => Real.exp (-m * x)) (𝓝[<] z.re)
      (𝓝 (Real.exp (-m * z.re))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto z.re).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hz] with x hx using hstep x hx

/-! ## Two soft lemmas on strong convergence of contractions -/

/-- Contractions that converge on a dense set converge strongly. -/
theorem tendsto_of_dense_of_contraction {α β E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter α} {F : α → E →L[ℂ] E} {G : E →L[ℂ] E}
    (hF : ∀ᶠ a in l, ‖F a‖ ≤ 1) (hG : ‖G‖ ≤ 1) {f : β → E} (hd : DenseRange f)
    (h : ∀ w, Tendsto (fun a => F a (f w)) l (𝓝 (G (f w)))) (v : E) :
    Tendsto (fun a => F a v) l (𝓝 (G v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp hd v (ε / 3) (by positivity)
  rw [dist_eq_norm] at hw
  filter_upwards [hF, Metric.tendsto_nhds.mp (h w) (ε / 3) (by positivity)] with a ha hwa
  rw [dist_eq_norm] at hwa ⊢
  have hdec : F a v - G v = F a (v - f w) + (F a (f w) - G (f w)) - G (v - f w) := by
    simp only [map_sub]
    abel
  have h1 : ‖F a (v - f w)‖ ≤ ‖v - f w‖ := by
    have := (F a).le_opNorm (v - f w)
    have h' := mul_le_mul_of_nonneg_right ha (norm_nonneg (v - f w))
    linarith
  have h2 : ‖G (v - f w)‖ ≤ ‖v - f w‖ := by
    have := G.le_opNorm (v - f w)
    have h' := mul_le_mul_of_nonneg_right hG (norm_nonneg (v - f w))
    linarith
  rw [hdec]
  calc _ ≤ ‖F a (v - f w) + (F a (f w) - G (f w))‖ + ‖G (v - f w)‖ := norm_sub_le _ _
    _ ≤ ‖F a (v - f w)‖ + ‖F a (f w) - G (f w)‖ + ‖G (v - f w)‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ < ε := by linarith

/-- Strong convergence of contractions is stable under convergent arguments. -/
theorem tendsto_apply_of_contraction {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter α} {F : α → E →L[ℂ] E} {u : α → E} {v y : E}
    (hF : ∀ᶠ a in l, ‖F a‖ ≤ 1) (h : Tendsto (fun a => F a v) l (𝓝 y))
    (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun a => F a (u a)) l (𝓝 y) := by
  have h0 : Tendsto (fun a => F a (u a - v)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hu)
    filter_upwards [hF] with a ha
    have := (F a).le_opNorm (u a - v)
    have h' := mul_le_mul_of_nonneg_right ha (norm_nonneg (u a - v))
    linarith
  have h1 := h0.add h
  rw [zero_add] at h1
  refine h1.congr fun a => ?_
  rw [map_sub, sub_add_cancel]

/-! ## The unitary real-time group -/

theorem one_add_mul_I_re_pos (t : ℝ) : 0 < ((1 : ℂ) + (t : ℂ) * Complex.I).re := by
  simp

/-- `S(1 + it)` is isometric relative to `T(1)`:
`‖S(1 + it) w‖ = ‖T(1) w‖`. -/
theorem norm_osHolomorphicSemigroup_one_add_mul_I (t : ℝ) (w : OSHilbert D.B) :
    ‖osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I) w‖ = ‖osTransfer D 1 w‖ := by
  have hz := one_add_mul_I_re_pos t
  have hz' : 0 < (conj ((1 : ℂ) + (t : ℂ) * Complex.I)).re := by
    rw [Complex.conj_re]; exact hz
  have h1re : 0 < (1 : ℂ).re := by simp
  have hstar : star (osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I))
        * osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I)
      = osTransfer D 1 * osTransfer D 1 := by
    rw [osHolomorphicSemigroup_star, ← osHolomorphicSemigroup_add D hz' hz,
      ← osHolomorphicSemigroup_one, ← osHolomorphicSemigroup_add D h1re h1re]
    congr 1
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hin : ⟪osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I) w,
        osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I) w⟫_ℂ
      = ⟪osTransfer D 1 w, osTransfer D 1 w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply, hstar, ContinuousLinearMap.mul_apply,
      osTransfer_inner_symm]
  have hsq : ‖osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I) w‖ ^ 2
      = ‖osTransfer D 1 w‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hin]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The real-time evolution as a bounded operator: the continuous extension of
`T(1) w ↦ S(1 + it) w` from the dense range of `T(1)`. -/
noncomputable def osUnitaryCLM (t : ℝ) : OSHilbert D.B →L[ℂ] OSHilbert D.B :=
  LinearMap.extendOfNorm
    (osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I)).toLinearMap
    (osTransfer D 1).toLinearMap

theorem osUnitaryCLM_apply_transfer_one (t : ℝ) (w : OSHilbert D.B) :
    osUnitaryCLM D t (osTransfer D 1 w)
      = osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I) w :=
  LinearMap.extendOfNorm_eq (f := (osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I)).toLinearMap)
    (e := (osTransfer D 1).toLinearMap) (osTransfer_denseRange D 1)
    ⟨1, fun x => by
      rw [one_mul]
      exact (norm_osHolomorphicSemigroup_one_add_mul_I D t x).le⟩ w

theorem osUnitaryCLM_norm_apply (t : ℝ) (v : OSHilbert D.B) : ‖osUnitaryCLM D t v‖ = ‖v‖ := by
  refine (osTransfer_denseRange D 1).induction_on v
    (isClosed_eq (osUnitaryCLM D t).continuous.norm continuous_norm) fun w => ?_
  rw [osUnitaryCLM_apply_transfer_one, norm_osHolomorphicSemigroup_one_add_mul_I]

theorem osUnitaryCLM_norm_le_one (t : ℝ) : ‖osUnitaryCLM D t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, osUnitaryCLM_norm_apply]

theorem osTransfer_one_sq_denseRange :
    DenseRange (fun w : OSHilbert D.B => osTransfer D 1 (osTransfer D 1 w)) :=
  (osTransfer_denseRange D 1).comp (osTransfer_denseRange D 1) (osTransfer D 1).continuous

theorem osUnitaryCLM_apply_transfer_one_sq (t : ℝ) (w : OSHilbert D.B) :
    osUnitaryCLM D t (osTransfer D 1 (osTransfer D 1 w))
      = osTransfer D 1 (osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I) w) := by
  have hz := one_add_mul_I_re_pos t
  have h1re : 0 < (1 : ℂ).re := by simp
  rw [osUnitaryCLM_apply_transfer_one, ← osHolomorphicSemigroup_one,
    ← osHolomorphicSemigroup_add_apply D hz h1re, ← osHolomorphicSemigroup_add_apply D h1re hz,
    add_comm]

theorem osUnitaryCLM_zero_apply (v : OSHilbert D.B) : osUnitaryCLM D 0 v = v := by
  refine (osTransfer_denseRange D 1).induction_on v
    (isClosed_eq (osUnitaryCLM D 0).continuous continuous_id) fun w => ?_
  rw [osUnitaryCLM_apply_transfer_one, Complex.ofReal_zero, zero_mul, add_zero,
    osHolomorphicSemigroup_one]

theorem osUnitaryCLM_add_apply (s t : ℝ) (v : OSHilbert D.B) :
    osUnitaryCLM D (s + t) v = osUnitaryCLM D s (osUnitaryCLM D t v) := by
  refine (osTransfer_one_sq_denseRange D).induction_on v
    (isClosed_eq (osUnitaryCLM D (s + t)).continuous
      ((osUnitaryCLM D s).continuous.comp (osUnitaryCLM D t).continuous)) fun w => ?_
  have hs := one_add_mul_I_re_pos s
  have ht := one_add_mul_I_re_pos t
  have hst := one_add_mul_I_re_pos (s + t)
  have h1re : 0 < (1 : ℂ).re := by simp
  rw [osUnitaryCLM_apply_transfer_one_sq, osUnitaryCLM_apply_transfer_one_sq,
    osUnitaryCLM_apply_transfer_one, ← osHolomorphicSemigroup_one,
    ← osHolomorphicSemigroup_add_apply D h1re hst, ← osHolomorphicSemigroup_add_apply D hs ht]
  congr 2
  push_cast
  ring

/-- **The unitary real-time group** `U(t) = T(1)^{it}` on the OS Hilbert space. -/
noncomputable def osUnitaryGroup (t : ℝ) : OSHilbert D.B ≃ₗᵢ[ℂ] OSHilbert D.B where
  toLinearEquiv := LinearEquiv.ofLinear (osUnitaryCLM D t).toLinearMap
    (osUnitaryCLM D (-t)).toLinearMap
    (LinearMap.ext fun v => by
      show osUnitaryCLM D t (osUnitaryCLM D (-t) v) = v
      rw [← osUnitaryCLM_add_apply, add_neg_cancel, osUnitaryCLM_zero_apply])
    (LinearMap.ext fun v => by
      show osUnitaryCLM D (-t) (osUnitaryCLM D t v) = v
      rw [← osUnitaryCLM_add_apply, neg_add_cancel, osUnitaryCLM_zero_apply])
  norm_map' := osUnitaryCLM_norm_apply D t

theorem osUnitaryGroup_apply (t : ℝ) (v : OSHilbert D.B) :
    osUnitaryGroup D t v = osUnitaryCLM D t v := rfl

theorem osUnitaryGroup_apply_transfer_one (t : ℝ) (w : OSHilbert D.B) :
    osUnitaryGroup D t (osTransfer D 1 w)
      = cfc (cpowKernelC (1 + (t : ℂ) * Complex.I)) (osTransfer D 1) w :=
  osUnitaryCLM_apply_transfer_one D t w

theorem osUnitaryGroup_zero : osUnitaryGroup D 0 = LinearIsometryEquiv.refl ℂ _ :=
  LinearIsometryEquiv.ext fun v => osUnitaryCLM_zero_apply D v

theorem osUnitaryGroup_add (s t : ℝ) (v : OSHilbert D.B) :
    osUnitaryGroup D (s + t) v = osUnitaryGroup D s (osUnitaryGroup D t v) :=
  osUnitaryCLM_add_apply D s t v

theorem osUnitaryGroup_neg (t : ℝ) : osUnitaryGroup D (-t) = (osUnitaryGroup D t).symm :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem osUnitaryGroup_vac (t : ℝ) : osUnitaryGroup D t (osVacuum D) = osVacuum D := by
  have h : osUnitaryGroup D t (osTransfer D 1 (osVacuum D)) = osVacuum D := by
    rw [osUnitaryGroup_apply, osUnitaryCLM_apply_transfer_one,
      osHolomorphicSemigroup_vac D (one_add_mul_I_re_pos t)]
  rwa [osTransfer_vac] at h

/-- `⟪U(s) x, U(t) y⟫ = ⟪x, U(t − s) y⟫`. -/
theorem osUnitaryGroup_inner (s t : ℝ) (x y : OSHilbert D.B) :
    ⟪osUnitaryGroup D s x, osUnitaryGroup D t y⟫_ℂ = ⟪x, osUnitaryGroup D (t - s) y⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map (osUnitaryGroup D s) x, ← osUnitaryGroup_add,
    add_sub_cancel]

/-- **Strong continuity** of the unitary group. -/
theorem osUnitaryGroup_strong_continuous (v : OSHilbert D.B) :
    Continuous (fun t : ℝ => osUnitaryGroup D t v) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine tendsto_of_dense_of_contraction (F := fun t : ℝ => osUnitaryCLM D t)
    (G := osUnitaryCLM D t₀) (Eventually.of_forall fun t => osUnitaryCLM_norm_le_one D t)
    (osUnitaryCLM_norm_le_one D t₀) (osTransfer_denseRange D 1) (fun w => ?_) v
  simp only [osUnitaryCLM_apply_transfer_one]
  have hc : Tendsto (fun t : ℝ => osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I)) (𝓝 t₀)
      (𝓝 (osHolomorphicSemigroup D (1 + (t₀ : ℂ) * Complex.I))) :=
    (osHolomorphicSemigroup_continuousAt D (one_add_mul_I_re_pos t₀)).tendsto.comp
      ((by fun_prop : Continuous fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I).tendsto t₀)
  exact ((ContinuousLinearMap.apply ℂ (OSHilbert D.B) w).continuous.tendsto _).comp hc

/-- **Exact Wick rotation**: the boundary value of the holomorphic semigroup on
the imaginary axis is the unitary group, in the strong topology. -/
theorem osWickRotation (v : OSHilbert D.B) (t : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ => osHolomorphicSemigroup D ((ε : ℂ) + (t : ℂ) * Complex.I) v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (osUnitaryGroup D t v)) := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hre : ∀ ε : ℝ, ((ε : ℂ) + (t : ℂ) * Complex.I).re = ε := fun ε => by simp
  refine tendsto_of_dense_of_contraction
    (F := fun ε : ℝ => osHolomorphicSemigroup D ((ε : ℂ) + (t : ℂ) * Complex.I))
    (G := osUnitaryCLM D t) ?_ (osUnitaryCLM_norm_le_one D t) (osTransfer_denseRange D 1)
    (fun w => ?_) v
  · filter_upwards [hpos] with ε hε
    exact osHolomorphicSemigroup_norm_le_one D (by rw [hre]; exact hε)
  · rw [osUnitaryCLM_apply_transfer_one]
    have h1re : 0 < (1 : ℂ).re := by simp
    have h0 : ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I + 1 = 1 + (t : ℂ) * Complex.I := by
      rw [Complex.ofReal_zero, zero_add, add_comm]
    have hc : Tendsto (fun ε : ℝ => osHolomorphicSemigroup D ((ε : ℂ) + (t : ℂ) * Complex.I + 1))
        (𝓝 0) (𝓝 (osHolomorphicSemigroup D (1 + (t : ℂ) * Complex.I))) := by
      have hca := osHolomorphicSemigroup_continuousAt D (one_add_mul_I_re_pos t)
      rw [← h0] at hca
      have := hca.tendsto.comp ((by fun_prop :
        Continuous fun ε : ℝ => (ε : ℂ) + (t : ℂ) * Complex.I + 1).tendsto 0)
      rw [h0] at this
      exact this
    have hcw := (((ContinuousLinearMap.apply ℂ (OSHilbert D.B) w).continuous.tendsto _).comp
      hc).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine hcw.congr' ?_
    filter_upwards [hpos] with ε hε
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
    rw [osHolomorphicSemigroup_add_apply D (by rw [hre]; exact hε) h1re,
      osHolomorphicSemigroup_one]

/-! ## Real-time two-point functions (time-translation matrix elements of OS vectors; 0+1-dimensional) -/

/-- The real-time (Minkowski) two-point function of two observables. -/
noncomputable def osRealTimeTwoPoint (f g : A) (t : ℝ) : ℂ :=
  ⟪osEmbed D.B f, osUnitaryGroup D t (osEmbed D.B g)⟫_ℂ

/-- The holomorphic two-point function on the lower half-plane `{Im z < 0}`. -/
noncomputable def osRealTimeTwoPointHol (f g : A) (z : ℂ) : ℂ :=
  ⟪osEmbed D.B f, osHolomorphicSemigroup D (Complex.I * z) (osEmbed D.B g)⟫_ℂ

/-- **Analyticity** of the two-point function in the lower half-plane. -/
theorem osRealTimeTwoPointHol_differentiableOn (f g : A) :
    DifferentiableOn ℂ (osRealTimeTwoPointHol D f g) {z : ℂ | z.im < 0} := by
  intro z hz
  have hre : 0 < (Complex.I * z).re := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    exact neg_pos.mpr hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ => osHolomorphicSemigroup D (Complex.I * z)) z :=
    (osHolomorphicSemigroup_hasDerivAt D hre).differentiableAt.comp z (by fun_prop)
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ => osHolomorphicSemigroup D (Complex.I * z) (osEmbed D.B g)) z :=
    h1.clm_apply (differentiableAt_const _)
  have h3 : DifferentiableAt ℂ (fun z : ℂ => innerSL ℂ (osEmbed D.B f)
      (osHolomorphicSemigroup D (Complex.I * z) (osEmbed D.B g))) z :=
    (innerSL ℂ (osEmbed D.B f)).differentiableAt.comp z h2
  exact h3.differentiableWithinAt

/-- **Boundary value**: the holomorphic two-point function tends to the
real-time one as the lower half-plane point approaches the real axis. -/
theorem osRealTimeTwoPointHol_wick_limit (f g : A) (t : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ => osRealTimeTwoPointHol D f g ((t : ℂ) - (ε : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (osRealTimeTwoPoint D f g t)) := by
  have e : ∀ ε : ℝ, Complex.I * ((t : ℂ) - (ε : ℂ) * Complex.I)
      = (ε : ℂ) + (t : ℂ) * Complex.I := fun ε => by
    linear_combination (-(ε : ℂ)) * Complex.I_mul_I
  have h := (tendsto_const_nhds (x := osEmbed D.B f)).inner (𝕜 := ℂ)
    (osWickRotation D (osEmbed D.B g) t)
  refine h.congr fun ε => ?_
  rw [osRealTimeTwoPointHol, e]

/-- **Euclidean restriction**: on the negative imaginary axis the holomorphic
two-point function is the Schwinger (reflection-positive) form. -/
theorem osRealTimeTwoPointHol_euclidean (f g : A) (τ : ℝ) (hτ : 0 < τ) :
    osRealTimeTwoPointHol D f g (-(τ : ℂ) * Complex.I) = D.B.form f (D.shift τ.toNNReal g) := by
  have e : Complex.I * (-(τ : ℂ) * Complex.I) = (τ : ℂ) := by
    linear_combination (-(τ : ℂ)) * Complex.I_mul_I
  rw [osRealTimeTwoPointHol, e, osHolomorphicSemigroup_eq_osTransfer D τ hτ,
    inner_osTransfer_embed]

/-- **Gram positivity** of the real-time two-point function. -/
theorem osRealTimeTwoPoint_positivity {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → A)
    (t : ι → ℝ) :
    0 ≤ (∑ j, ∑ k, starRingEnd ℂ (c j) * c k
      * osRealTimeTwoPoint D (f j) (f k) (t k - t j)).re := by
  set ψ : OSHilbert D.B := ∑ j, c j • osUnitaryGroup D (t j) (osEmbed D.B (f j)) with hψ
  have h : (∑ j, ∑ k, starRingEnd ℂ (c j) * c k
      * osRealTimeTwoPoint D (f j) (f k) (t k - t j)) = ⟪ψ, ψ⟫_ℂ := by
    rw [hψ, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, osUnitaryGroup_inner, osRealTimeTwoPoint]
    ring
  rw [h]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- The vacuum two-point function is identically `1`. -/
theorem osRealTimeTwoPoint_vac_invariance (t : ℝ) : osRealTimeTwoPoint D D.vac D.vac t = 1 := by
  rw [osRealTimeTwoPoint, show osEmbed D.B D.vac = osVacuum D from rfl, osUnitaryGroup_vac,
    osVacuum, osEmbed_inner, D.vac_norm]

/-! ## Vacuum chains of bounded operators -/

/-- The chain vector `Φ₀ S(ζ₀) Φ₁ S(ζ₁) ⋯ S(ζₙ₋₁) Φₙ Ω` in complex
time-difference variables. -/
noncomputable def osChainHol :
    (n : ℕ) → (Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B)) → (Fin n → ℂ) → OSHilbert D.B
  | 0, Φ, _ => Φ 0 (osVacuum D)
  | n + 1, Φ, ζ =>
      Φ 0 (osHolomorphicSemigroup D (ζ 0) (osChainHol n (Fin.tail Φ) (Fin.tail ζ)))

/-- The chain vector `Φ₀ U(t₀) Φ₁ U(t₁) ⋯ U(tₙ₋₁) Φₙ Ω` in real time-difference
variables. -/
noncomputable def osChainMink :
    (n : ℕ) → (Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B)) → (Fin n → ℝ) → OSHilbert D.B
  | 0, Φ, _ => Φ 0 (osVacuum D)
  | n + 1, Φ, t =>
      Φ 0 (osUnitaryGroup D (t 0) (osChainMink n (Fin.tail Φ) (Fin.tail t)))

/-- The holomorphic vacuum chain on `{ζ | ∀ k, 0 < Re ζₖ}` in time differences. -/
noncomputable def vacuumChainFunctionalHol {n : ℕ}
    (Φ : Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B)) (ζ : Fin n → ℂ) : ℂ :=
  ⟪osVacuum D, osChainHol D n Φ ζ⟫_ℂ

/-- The real-time vacuum chain with `n` time differences. -/
noncomputable def vacuumChainFunctional {n : ℕ}
    (Φ : Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B)) (t : Fin n → ℝ) : ℂ :=
  ⟪osVacuum D, osChainMink D n Φ t⟫_ℂ

theorem osChainHol_differentiableAt (n : ℕ)
    (Φ : Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B)) (ζ : Fin n → ℂ)
    (hζ : ∀ k, 0 < (ζ k).re) : DifferentiableAt ℂ (osChainHol D n Φ) ζ := by
  induction n with
  | zero =>
      have h : osChainHol D 0 Φ = fun _ => Φ 0 (osVacuum D) := by
        funext ζ
        rfl
      rw [h]
      exact differentiableAt_const _
  | succ n ih =>
      have hT := ih (Fin.tail Φ) (Fin.tail ζ) (fun k => hζ k.succ)
      have htail : DifferentiableAt ℂ (fun ζ : Fin (n + 1) → ℂ => Fin.tail ζ) ζ := by
        show DifferentiableAt ℂ (fun ζ : Fin (n + 1) → ℂ => fun k : Fin n => ζ k.succ) ζ
        fun_prop
      have hS : DifferentiableAt ℂ
          (fun ζ : Fin (n + 1) → ℂ => osHolomorphicSemigroup D (ζ 0)) ζ :=
        DifferentiableAt.comp (g := osHolomorphicSemigroup D)
          (f := fun ζ : Fin (n + 1) → ℂ => ζ 0) ζ
          (osHolomorphicSemigroup_hasDerivAt D (hζ 0)).differentiableAt (by fun_prop)
      have hC : DifferentiableAt ℂ
          (fun ζ : Fin (n + 1) → ℂ => osChainHol D n (Fin.tail Φ) (Fin.tail ζ)) ζ :=
        hT.comp ζ htail
      have h := (Φ 0).differentiableAt.comp ζ (hS.clm_apply hC)
      exact h

/-- Joint analyticity in the time differences on a product of right half-planes. -/
theorem vacuumChainFunctionalHol_differentiableOn {n : ℕ}
    (Φ : Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B)) :
    DifferentiableOn ℂ (vacuumChainFunctionalHol D Φ) {ζ : Fin n → ℂ | ∀ k, 0 < (ζ k).re} := by
  intro ζ hζ
  have h : DifferentiableAt ℂ
      (fun ζ : Fin n → ℂ => innerSL ℂ (osVacuum D) (osChainHol D n Φ ζ)) ζ :=
    (innerSL ℂ (osVacuum D)).differentiableAt.comp ζ (osChainHol_differentiableAt D n Φ ζ hζ)
  exact h.differentiableWithinAt

theorem osChainHol_wick (n : ℕ) (Φ : Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B))
    (t : Fin n → ℝ) :
    Tendsto (fun ε : ℝ => osChainHol D n Φ (fun k => (ε : ℂ) + (t k : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (osChainMink D n Φ t)) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
      have hT := ih (Fin.tail Φ) (Fin.tail t)
      have hF : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ‖osHolomorphicSemigroup D ((ε : ℂ) + (t 0 : ℂ) * Complex.I)‖ ≤ 1 := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact osHolomorphicSemigroup_norm_le_one D (by simpa using hε)
      have h := tendsto_apply_of_contraction
        (F := fun ε : ℝ => osHolomorphicSemigroup D ((ε : ℂ) + (t 0 : ℂ) * Complex.I))
        hF (osWickRotation D (osChainMink D n (Fin.tail Φ) (Fin.tail t)) (t 0)) hT
      exact ((Φ 0).continuous.tendsto _).comp h

/-- Wick rotation with a common positive real part recovers the real-time chain. -/
theorem vacuumChainFunctionalHol_wick_limit {n : ℕ}
    (Φ : Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B)) (t : Fin n → ℝ) :
    Tendsto (fun ε : ℝ => vacuumChainFunctionalHol D Φ (fun k => (ε : ℂ) + (t k : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (vacuumChainFunctional D Φ t)) :=
  (tendsto_const_nhds (x := osVacuum D)).inner (𝕜 := ℂ) (osChainHol_wick D n Φ t)

theorem vacuumChainFunctional_zero (Φ : Fin 1 → (OSHilbert D.B →L[ℂ] OSHilbert D.B))
    (t : Fin 0 → ℝ) : vacuumChainFunctional D Φ t = ⟪osVacuum D, Φ 0 (osVacuum D)⟫_ℂ := rfl

theorem vacuumChainFunctional_one (Φ : Fin 2 → (OSHilbert D.B →L[ℂ] OSHilbert D.B))
    (t : Fin 1 → ℝ) :
    vacuumChainFunctional D Φ t
      = ⟪osVacuum D, Φ 0 (osUnitaryGroup D (t 0) (Φ 1 (osVacuum D)))⟫_ℂ := rfl

/-- Consistency: the `1`-time-difference functional of operators that create the
embedded observables from the vacuum is the two-point function. -/
theorem vacuumChainFunctional_one_eq_twoPoint (Φ : Fin 2 → (OSHilbert D.B →L[ℂ] OSHilbert D.B))
    (t : Fin 1 → ℝ) (f g : A) (hf : star (Φ 0) (osVacuum D) = osEmbed D.B f)
    (hg : Φ 1 (osVacuum D) = osEmbed D.B g) :
    vacuumChainFunctional D Φ t = osRealTimeTwoPoint D f g (t 0) := by
  rw [vacuumChainFunctional_one, hg, osRealTimeTwoPoint, ← hf, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-! ## Gap inheritance from exponential clustering -/

variable {D} in
/-- **Gap inheritance on the open right half-plane**: exponential clustering of
the OS form gives `‖T(1)^z − |Ω⟩⟨Ω|‖ ≤ e^{-m Re z}` for `Re z > 0`. -/
theorem osHolomorphicSemigroup_gap {m : ℝ} (hclust : OSExpClustering D m) {z : ℂ}
    (hz : 0 < z.re) :
    ‖osHolomorphicSemigroup D z - vacuumProjectionC (osVacuum D)‖ ≤ Real.exp (-m * z.re) :=
  osHolomorphicSemigroup_gap_of_bound D (osTransfer_projected_norm_le hclust) hz

/-! ## The master assembly -/

/-- **The assembled statement.**  Everything Layers 1–4 derive from OS data with
exponential clustering, in one proposition.  All fields are statements about the
abstract OS Hilbert space of the given data; none of them is about a specific
quantum field theory. -/
structure OSTimeEvolutionGapPackage (D : OSData A) (m : ℝ) : Prop where
  /-- The mass is strictly positive. -/
  mass_pos : 0 < m
  /-- Gap of the Euclidean transfer semigroup. -/
  transfer_gap : ∀ t : NNReal,
    ‖projectedTransferC (osTransfer D t) (osVacuum D)‖ ≤ Real.exp (-m * (t : ℝ))
  /-- Uniqueness of the vacuum. -/
  vacuum_unique : ∀ v : OSHilbert D.B,
    (∀ t : NNReal, osTransfer D t v = v) ↔ v ∈ Submodule.span ℂ {osVacuum D}
  /-- Spectrum of the transfer operators. -/
  transfer_spectrum : ∀ t : NNReal, 0 < (t : ℝ) →
    spectrum ℝ (osTransfer D t) ⊆ {1} ∪ Set.Icc 0 (Real.exp (-m * (t : ℝ)))
  /-- The vacuum has zero energy. -/
  ham_vacuum : osHam D ⟨osVacuum D, osVacuum_mem_osHamDomain D⟩ = 0
  /-- The Hamiltonian is symmetric. -/
  ham_symm : ∀ u v : osHamDomain D,
    ⟪(u : OSHilbert D.B), osHam D v⟫_ℂ = ⟪osHam D u, (v : OSHilbert D.B)⟫_ℂ
  /-- The Hamiltonian is non-negative. -/
  ham_nonneg : ∀ v : osHamDomain D, 0 ≤ (⟪(v : OSHilbert D.B), osHam D v⟫_ℂ).re
  /-- Quadratic-form lower bound on the vacuum complement for the time generator. -/
  ham_gap : ∀ v : osHamDomain D, ⟪osVacuum D, (v : OSHilbert D.B)⟫_ℂ = 0 →
    m * ‖(v : OSHilbert D.B)‖ ^ 2 ≤ (⟪(v : OSHilbert D.B), osHam D v⟫_ℂ).re
  /-- No eigenvalue of the Hamiltonian in `(−∞, m) \ {0}`. -/
  ham_no_eigenvalue : ∀ lam : ℝ, lam < m → lam ≠ 0 → ∀ v : osHamDomain D,
    osHam D v = (lam : ℂ) • (v : OSHilbert D.B) → (v : OSHilbert D.B) = 0
  /-- `H + z` is boundedly invertible on `Ω^⊥` for `Re z > −m`. -/
  ham_resolvent : ∀ z : ℂ, -m < z.re → ∃ R : OSHilbert D.B →L[ℂ] OSHilbert D.B,
    ‖R‖ ≤ 1 / (z.re + m)
      ∧ (∀ v : OSHilbert D.B, ⟪osVacuum D, v⟫_ℂ = 0 →
          ∃ h : R v ∈ osHamDomain D, osHam D ⟨R v, h⟩ + z • R v = v)
      ∧ (∀ v : osHamDomain D, ⟪osVacuum D, (v : OSHilbert D.B)⟫_ℂ = 0 →
          R (osHam D v + z • (v : OSHilbert D.B)) = (v : OSHilbert D.B))
  /-- The holomorphic semigroup extends the transfer semigroup. -/
  hol_real : ∀ t : ℝ, 0 < t → osHolomorphicSemigroup D (t : ℂ) = osTransfer D t.toNNReal
  /-- Semigroup law on the right half-plane. -/
  hol_add : ∀ z₁ z₂ : ℂ, 0 < z₁.re → 0 < z₂.re →
    osHolomorphicSemigroup D (z₁ + z₂)
      = osHolomorphicSemigroup D z₁ * osHolomorphicSemigroup D z₂
  /-- Operator-norm holomorphy on the right half-plane. -/
  hol_differentiable : DifferentiableOn ℂ (osHolomorphicSemigroup D) {z : ℂ | 0 < z.re}
  /-- Gap on the right half-plane. -/
  hol_gap : ∀ z : ℂ, 0 < z.re →
    ‖osHolomorphicSemigroup D z - vacuumProjectionC (osVacuum D)‖ ≤ Real.exp (-m * z.re)
  /-- The real-time evolution is a one-parameter group. -/
  unitary_add : ∀ (s t : ℝ) (v : OSHilbert D.B),
    osUnitaryGroup D (s + t) v = osUnitaryGroup D s (osUnitaryGroup D t v)
  /-- The real-time evolution fixes the vacuum. -/
  unitary_vac : ∀ t : ℝ, osUnitaryGroup D t (osVacuum D) = osVacuum D
  /-- The real-time evolution is strongly continuous. -/
  unitary_continuous : ∀ v : OSHilbert D.B, Continuous (fun t : ℝ => osUnitaryGroup D t v)
  /-- Wick rotation: the real-time group is the boundary value of the
  holomorphic semigroup. -/
  wick_rotation : ∀ (v : OSHilbert D.B) (t : ℝ),
    Tendsto (fun ε : ℝ => osHolomorphicSemigroup D ((ε : ℂ) + (t : ℂ) * Complex.I) v)
      (𝓝[>] 0) (𝓝 (osUnitaryGroup D t v))
  /-- Analyticity of the two-point function in the lower half-plane. -/
  realTime_holomorphic : ∀ f g : A,
    DifferentiableOn ℂ (osRealTimeTwoPointHol D f g) {z : ℂ | z.im < 0}
  /-- The real-time two-point function is the boundary value. -/
  realTime_boundary : ∀ (f g : A) (t : ℝ),
    Tendsto (fun ε : ℝ => osRealTimeTwoPointHol D f g ((t : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (osRealTimeTwoPoint D f g t))
  /-- At imaginary time the analytic two-point function is the Euclidean form. -/
  realTime_euclidean : ∀ (f g : A) (τ : ℝ), 0 < τ →
    osRealTimeTwoPointHol D f g (-(τ : ℂ) * Complex.I) = D.B.form f (D.shift τ.toNNReal g)
  /-- Positivity of the real-time two-point function. -/
  realTime_positive : ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A) (t : Fin n → ℝ),
    0 ≤ (∑ j, ∑ k, starRingEnd ℂ (c j) * c k
      * osRealTimeTwoPoint D (f j) (f k) (t k - t j)).re
  /-- The vacuum expectation is time independent and normalized. -/
  realTime_vacuum : ∀ t : ℝ, osRealTimeTwoPoint D D.vac D.vac t = 1
  /-- Joint analyticity of the chain in the `n` time differences. -/
  chain_holomorphic : ∀ (n : ℕ) (Φ : Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B)),
    DifferentiableOn ℂ (vacuumChainFunctionalHol D Φ) {ζ : Fin n → ℂ | ∀ k, 0 < (ζ k).re}
  /-- The real-time chain is the boundary value along a common regulator. -/
  chain_boundary : ∀ (n : ℕ) (Φ : Fin (n + 1) → (OSHilbert D.B →L[ℂ] OSHilbert D.B))
    (t : Fin n → ℝ),
    Tendsto (fun ε : ℝ => vacuumChainFunctionalHol D Φ (fun k => (ε : ℂ) + (t k : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (vacuumChainFunctional D Φ t))

variable {D} in
/-- **Master assembly.**  OS data with per-observable exponential clustering at
rate `m` yield: a gapped contractive transfer semigroup with unique vacuum; a
symmetric non-negative Hamiltonian with `H Ω = 0`, `H ≥ m` on `Ω^⊥` and bounded
resolvent of `H + z` there for `Re z > −m`; a norm-holomorphic semigroup on the
right half-plane with the same gap; a strongly continuous unitary real-time
group obtained from it by Wick rotation, Gram positivity for the two-point
kernel and holomorphic boundary values for chains of supplied bounded operators.

The hypotheses (`OSData`, `OSExpClustering`) are inputs to this theorem.
The conclusion concerns time translations on an
abstract Hilbert space and contains no fields, locality or Lorentz covariance.
It is not a Wightman reconstruction of a quantum field theory and makes no
statement about Yang–Mills. -/
theorem os_time_translation_reconstruction_of_expClustering {m : ℝ}
    (hclust : OSExpClustering D m) : OSTimeEvolutionGapPackage D m where
  mass_pos := hclust.mass_pos
  transfer_gap := osTransfer_projected_norm_le hclust
  vacuum_unique := osTransfer_vacuum_unique_of_expClustering hclust
  transfer_spectrum t ht := (osTransfer_spectrum_subset_gap hclust t ht).1
  ham_vacuum := osHam_vacuum D
  ham_symm := osHam_symm D
  ham_nonneg v := (osHam_nonneg D v).1
  ham_gap := osHam_spectral_gap_form hclust
  ham_no_eigenvalue _ hlam hlam0 v hev := osHam_no_eigenvalue_in_gap hclust hlam hlam0 v hev
  ham_resolvent z hz :=
    ⟨osProjectedResolvent D hclust z, osProjectedResolvent_norm_le hclust hz,
      fun v hv => ⟨osProjectedResolvent_mem_osHamDomain hclust hz v hv,
        osProjectedResolvent_right_inv hclust hz v hv⟩,
      fun v hv => osProjectedResolvent_left_inv hclust hz v hv⟩
  hol_real := osHolomorphicSemigroup_eq_osTransfer D
  hol_add _ _ h₁ h₂ := osHolomorphicSemigroup_add D h₁ h₂
  hol_differentiable := osHolomorphicSemigroup_differentiableOn D
  hol_gap _ hz := osHolomorphicSemigroup_gap hclust hz
  unitary_add := osUnitaryGroup_add D
  unitary_vac := osUnitaryGroup_vac D
  unitary_continuous := osUnitaryGroup_strong_continuous D
  wick_rotation := osWickRotation D
  realTime_holomorphic := osRealTimeTwoPointHol_differentiableOn D
  realTime_boundary := osRealTimeTwoPointHol_wick_limit D
  realTime_euclidean := osRealTimeTwoPointHol_euclidean D
  realTime_positive _ c f t := osRealTimeTwoPoint_positivity D c f t
  realTime_vacuum := osRealTimeTwoPoint_vac_invariance D
  chain_holomorphic _ Φ := vacuumChainFunctionalHol_differentiableOn D Φ
  chain_boundary _ Φ t := vacuumChainFunctionalHol_wick_limit D Φ t

/-! ## A concrete, sharp, non-vacuous realization -/


/-- The massive two-level system clusters exponentially at exactly its mass. -/
theorem twoLevelData_expClustering {m : ℝ} (hm : 0 < m) :
    OSExpClustering (twoLevelData m hm.le) m where
  mass_pos := hm
  decay f := by
    refine ⟨‖f.2‖ ^ 2, fun t => ?_⟩
    have h : (twoLevelData m hm.le).B.form f ((twoLevelData m hm.le).shift t f)
        - (twoLevelData m hm.le).B.form f (twoLevelData m hm.le).vac
          * (twoLevelData m hm.le).B.form (twoLevelData m hm.le).vac f
        = ((Real.exp (-(m * (t : ℝ))) : ℝ) : ℂ) * (starRingEnd ℂ f.2 * f.2) := by
      simp only [twoLevelData_B, twoLevelData_shift, twoLevelData_vac, twoLevelForm_form,
        twoLevelShift_apply, map_one, map_zero]
      ring
    rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_conj, neg_mul, mul_comm, sq]

/-- The excited vector of the two-level system. -/
noncomputable def twoLevelExcited (m : ℝ) (hm : 0 ≤ m) : OSHilbert (twoLevelData m hm).B :=
  osEmbed (twoLevelData m hm).B (0, 1)

theorem twoLevelExcited_norm (m : ℝ) (hm : 0 ≤ m) : ‖twoLevelExcited m hm‖ = 1 := by
  rw [twoLevelExcited, osEmbed_norm]
  simp

theorem twoLevelExcited_orth (m : ℝ) (hm : 0 ≤ m) :
    ⟪osVacuum (twoLevelData m hm), twoLevelExcited m hm⟫_ℂ = 0 := by
  rw [twoLevelExcited, osVacuum, osEmbed_inner]
  simp

/-- The excited vector is an eigenvector of every transfer operator, with
eigenvalue `e^{-mt}`. -/
theorem twoLevel_osTransfer_excited (m : ℝ) (hm : 0 ≤ m) (t : NNReal) :
    osTransfer (twoLevelData m hm) t (twoLevelExcited m hm)
      = ((Real.exp (-(m * (t : ℝ))) : ℝ) : ℂ) • twoLevelExcited m hm := by
  rw [twoLevelExcited, osTransfer_embed, ← map_smul]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

/-- **Exact sharpness**: in the massive two-level system the gap bound of
`osTransfer_projected_norm_le` is an equality for every `t ≥ 0`. -/
theorem twoLevelData_projected_norm_eq {m : ℝ} (hm : 0 < m) (t : NNReal) :
    ‖projectedTransferC (osTransfer (twoLevelData m hm.le) t) (osVacuum (twoLevelData m hm.le))‖
      = Real.exp (-m * (t : ℝ)) := by
  refine le_antisymm (osTransfer_projected_norm_le (twoLevelData_expClustering hm) t) ?_
  have h := (projectedTransferC (osTransfer (twoLevelData m hm.le) t)
    (osVacuum (twoLevelData m hm.le))).le_opNorm (twoLevelExcited m hm.le)
  rw [projectedTransferC_of_orth _ t (twoLevelExcited_orth m hm.le), twoLevel_osTransfer_excited,
    norm_smul, twoLevelExcited_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h
  rwa [neg_mul]

/-- **Non-vacuity of the master theorem**: the massive two-level system
satisfies `OSData` and `OSExpClustering`, hence the full assembled statement. -/
theorem twoLevelData_timeEvolutionGapPackage {m : ℝ} (hm : 0 < m) :
    OSTimeEvolutionGapPackage (twoLevelData m hm.le) m :=
  os_time_translation_reconstruction_of_expClustering (twoLevelData_expClustering hm)

/-- In the two-level system the real-time evolution rotates the excited vector:
`U(t) e = e^{-imt} e`. -/
theorem twoLevel_osUnitaryGroup_excited {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    osUnitaryGroup (twoLevelData m hm) t (twoLevelExcited m hm)
      = Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) • twoLevelExcited m hm := by
  have hT : osTransfer (twoLevelData m hm) 1 (((Real.exp m : ℝ) : ℂ) • twoLevelExcited m hm)
      = twoLevelExcited m hm := by
    rw [map_smul, twoLevel_osTransfer_excited, smul_smul, ← Complex.ofReal_mul,
      ← Real.exp_add, NNReal.coe_one, mul_one, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_smul]
  have hS := osHolomorphicSemigroup_eigen (twoLevelData m hm)
    (twoLevel_osTransfer_excited m hm) (one_add_mul_I_re_pos t)
  calc osUnitaryGroup (twoLevelData m hm) t (twoLevelExcited m hm)
      = osUnitaryGroup (twoLevelData m hm) t (osTransfer (twoLevelData m hm) 1
          (((Real.exp m : ℝ) : ℂ) • twoLevelExcited m hm)) := by rw [hT]
    _ = osHolomorphicSemigroup (twoLevelData m hm) (1 + (t : ℂ) * Complex.I)
          (((Real.exp m : ℝ) : ℂ) • twoLevelExcited m hm) :=
        osUnitaryGroup_apply_transfer_one _ t _
    _ = Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) • twoLevelExcited m hm := by
        rw [map_smul, hS, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2
        ring

/-- **The real-time evolution is non-trivial**: at time `π / m` the excited
vector of the two-level system has changed sign. -/
theorem twoLevelData_osUnitaryGroup_ne_refl {m : ℝ} (hm : 0 < m) :
    osUnitaryGroup (twoLevelData m hm.le) (Real.pi / m) ≠ LinearIsometryEquiv.refl ℂ _ := by
  intro h
  have h1 := twoLevel_osUnitaryGroup_excited hm.le (Real.pi / m)
  rw [h, LinearIsometryEquiv.coe_refl, id_eq] at h1
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have he : -((m : ℂ) * ((Real.pi / m : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [he, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one, neg_one_smul] at h1
  have h2 : twoLevelExcited m hm.le = 0 := by
    have h3 : (2 : ℂ) • twoLevelExcited m hm.le = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h1
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  have h4 := twoLevelExcited_norm m hm.le
  rw [h2, norm_zero] at h4
  exact zero_ne_one h4

end YangMills.OS
