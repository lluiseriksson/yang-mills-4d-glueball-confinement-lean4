/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under the GNU Affero General Public License v3.0
as described in the file LICENSE.
Authors: Lluis Eriksson

M5 surgical formalization, Layer 3: spectral-gap inheritance for the OS transfer
semigroup, its infinitesimal generator, and the Laplace-transform resolvent.
-/

import Mathlib
import YangMills.OS.OSSemigroup
import YangMills.OS.SharpBridge
import YangMills.OS.DenseClustering

/-!
# Spectral gap of the OS transfer semigroup and of its generator

## What this module proves

Input: `OSData` (Layer 2) together with `OSExpClustering D m` — exponential
decay at rate `m > 0` of the truncated two-point form `B(f, S_t f) − B(f,Ω)B(Ω,f)`
with a constant that may depend on the observable `f` in an arbitrary way.

Output, all on the abstract OS Hilbert space `OSHilbert D.B`:

* `osTransfer_projected_norm_le` — `‖T(t) − |Ω⟩⟨Ω|‖ ≤ e^{-mt}` for every `t ≥ 0`
  (through `sharp_clustering_iff_gap`, so no uniformity of constants is used);
* `osTransfer_norm_le_of_orth`, `osTransfer_vacuum_unique_of_expClustering`;
* `osTransfer_spectrum_nonneg`, `osTransfer_spectrum_subset_gap` —
  `spec T(t) ⊆ {1} ∪ [0, e^{-mt}]`;
* `osHamDomain`, `osHam` — the generator `H = −d/dt T(t)|_{t=0⁺}` on its natural
  domain, symmetric and non-negative, with `HΩ = 0`;
* `osHam_spectral_gap_form`, `osHam_gap_norm_lower_bound`,
  `osHam_no_eigenvalue_in_gap` — the gap of `H` on `Ω^⊥` in quadratic-form,
  norm and eigenvalue form;
* `osProjectedResolvent` — the Laplace transform of the projected semigroup, a
  bounded operator with `‖R(z)‖ ≤ 1/(Re z + m)` on `Re z > −m`, which is a
  two-sided inverse of `H + z` on `Ω^⊥`.

## What this module does NOT prove

It is abstract functional analysis.  `OSExpClustering` is a *hypothesis*: nothing
here derives exponential clustering for any gauge theory, constructs a
Yang–Mills measure, or takes a continuum limit.  Self-adjointness of `H` (as an
unbounded operator, i.e. density of the domain together with the range
condition on the whole space) is not stated; what is proved is symmetry,
non-negativity, and the resolvent identities on the orthogonal complement of the
vacuum.  M4/M5/Clay remain OPEN.

The expected axiom list is `[propext, Classical.choice, Quot.sound]`.
-/

namespace YangMills.OS

open scoped InnerProductSpace
open Filter Topology MeasureTheory

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A]

/-! ## Exponential clustering -/

/-- **Exponential clustering of the OS form** at rate `m`: the truncated
two-point function of every observable decays like `e^{-mt}`, with a constant
depending on the observable in an arbitrary way (no uniformity). -/
structure OSExpClustering (D : OSData A) (m : ℝ) : Prop where
  /-- The mass is strictly positive. -/
  mass_pos : 0 < m
  /-- Per-observable exponential decay of the truncated two-point function. -/
  decay : ∀ f : A, ∃ C : ℝ, ∀ t : NNReal,
    ‖D.B.form f (D.shift t f) - D.B.form f D.vac * D.B.form D.vac f‖
      ≤ C * Real.exp (-m * (t : ℝ))

/-- The real part of `⟪y, y⟫` is `‖y‖²` (stated with `Complex.re`). -/
theorem re_inner_self_C {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (y : H) :
    (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y

/-- The imaginary part of `⟪y, y⟫` vanishes (stated with `Complex.im`). -/
theorem im_inner_self_C {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (y : H) :
    (⟪y, y⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) y

set_option synthInstance.maxHeartbeats 400000 in
/-- Bounded operators on a complex Hilbert space have non-negative real spectrum
when they are non-negative (instance search needs a raised budget, so the fact
is recorded once here). -/
theorem clm_nonnegSpectrumClass_real (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : NonnegSpectrumClass ℝ (H →L[ℂ] H) :=
  inferInstance

variable (D : OSData A)

/-- The OS Hilbert space contains the unit vacuum, hence is nontrivial. -/
theorem osHilbert_nontrivial : Nontrivial (OSHilbert D.B) :=
  ⟨⟨osVacuum D, 0, fun h => by
    have h1 := osVacuum_norm D
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩⟩

/-- The real and complex scalar actions on the pre-Hilbert quotient are compatible. -/
theorem osPreHilbert_isScalarTower (B : OSSesquilinearForm A) :
    IsScalarTower ℝ ℂ (OSPreHilbert B) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The real and complex scalar actions on the OS Hilbert space are compatible
(the completion carries its own real structure, so this is not automatic). -/
theorem osHilbert_isScalarTower (B : OSSesquilinearForm A) :
    IsScalarTower ℝ ℂ (OSHilbert B) := by
  haveI := osPreHilbert_isScalarTower B
  refine ⟨fun r c x => ?_⟩
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq (continuous_const_smul (r • c))
      ((continuous_const_smul r).comp (continuous_const_smul c))
  · intro a
    rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul,
      ← UniformSpace.Completion.coe_smul, smul_assoc]

theorem inner_osVacuum_self : ⟪osVacuum D, osVacuum D⟫_ℂ = 1 :=
  (osTransfer_vacuumTransferC D 0).inner_vacuum_self

/-- The vacuum component is invariant under the transfer semigroup. -/
theorem inner_osVacuum_osTransfer (t : NNReal) (v : OSHilbert D.B) :
    ⟪osVacuum D, osTransfer D t v⟫_ℂ = ⟪osVacuum D, v⟫_ℂ := by
  rw [← osTransfer_inner_symm, osTransfer_vac]

/-- The projected transfer operator maps into the orthogonal complement of the
vacuum. -/
theorem inner_osVacuum_projected (t : NNReal) (v : OSHilbert D.B) :
    ⟪osVacuum D, projectedTransferC (osTransfer D t) (osVacuum D) v⟫_ℂ = 0 := by
  rw [projectedTransferC_apply, inner_sub_right, inner_smul_right, inner_osVacuum_osTransfer,
    inner_osVacuum_self, mul_one, sub_self]

/-- `T(s) (T(t) − P) = T(s+t) − P`. -/
theorem osTransfer_projected_apply (s t : NNReal) (v : OSHilbert D.B) :
    osTransfer D s (projectedTransferC (osTransfer D t) (osVacuum D) v)
      = projectedTransferC (osTransfer D (s + t)) (osVacuum D) v := by
  rw [projectedTransferC_apply, projectedTransferC_apply, map_sub, map_smul, osTransfer_vac,
    osTransfer_add_apply]

/-- The projected transfer operators form a semigroup for `s, t ≥ 0`. -/
theorem projectedTransferC_osTransfer_mul (s t : NNReal) :
    projectedTransferC (osTransfer D s) (osVacuum D)
        * projectedTransferC (osTransfer D t) (osVacuum D)
      = projectedTransferC (osTransfer D (s + t)) (osVacuum D) := by
  ext v
  rw [ContinuousLinearMap.mul_apply, projectedTransferC_apply (osTransfer D s),
    inner_osVacuum_projected, zero_smul, sub_zero, osTransfer_projected_apply]

/-- On `Ω^⊥` the projected transfer operator is the transfer operator. -/
theorem projectedTransferC_of_orth (t : NNReal) {v : OSHilbert D.B}
    (hv : ⟪osVacuum D, v⟫_ℂ = 0) :
    projectedTransferC (osTransfer D t) (osVacuum D) v = osTransfer D t v := by
  rw [projectedTransferC_apply, hv, zero_smul, sub_zero]

/-! ## Gap inheritance for the semigroup -/

variable {D} {m : ℝ}

/-- **Spectral-gap inheritance.**  Per-observable exponential clustering of the
form forces the operator-norm bound `‖T(t) − |Ω⟩⟨Ω|‖ ≤ e^{-mt}` for all `t ≥ 0`. -/
theorem osTransfer_projected_norm_le (hclust : OSExpClustering D m) (t : NNReal) :
    ‖projectedTransferC (osTransfer D t) (osVacuum D)‖ ≤ Real.exp (-m * (t : ℝ)) := by
  haveI := osHilbert_nontrivial D
  refine (sharp_clustering_iff_gap (osTransfer_vacuumTransferC D t) (Real.exp_pos _).le).mpr
    ⟨Set.range (osEmbed D.B), Dense.mono Submodule.subset_span (osEmbed_denseRange D.B), ?_⟩
  rintro _ ⟨f, rfl⟩
  obtain ⟨C, hC⟩ := hclust.decay f
  refine ⟨C, fun n => ?_⟩
  rw [connCorrC_osTransfer]
  have h := hC (n • t)
  have he : Real.exp (-m * ((n • t : NNReal) : ℝ)) = Real.exp (-m * (t : ℝ)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast [nsmul_eq_mul]
    ring
  rwa [he] at h

/-- Exponential decay of the semigroup on the orthogonal complement of the vacuum. -/
theorem osTransfer_norm_le_of_orth (hclust : OSExpClustering D m) (t : NNReal)
    (v : OSHilbert D.B) (hv : ⟪osVacuum D, v⟫_ℂ = 0) :
    ‖osTransfer D t v‖ ≤ Real.exp (-m * (t : ℝ)) * ‖v‖ := by
  rw [← projectedTransferC_of_orth D t hv]
  exact ((projectedTransferC (osTransfer D t) (osVacuum D)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (osTransfer_projected_norm_le hclust t) (norm_nonneg v))

/-- Pointwise decay of the projected semigroup. -/
theorem norm_projected_apply_le (hclust : OSExpClustering D m) (t : NNReal)
    (v : OSHilbert D.B) :
    ‖projectedTransferC (osTransfer D t) (osVacuum D) v‖ ≤ Real.exp (-m * (t : ℝ)) * ‖v‖ :=
  ((projectedTransferC (osTransfer D t) (osVacuum D)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (osTransfer_projected_norm_le hclust t) (norm_nonneg v))

/-- **Uniqueness of the vacuum** from exponential clustering: the vectors fixed
by the whole semigroup are exactly the multiples of the vacuum. -/
theorem osTransfer_vacuum_unique_of_expClustering (hclust : OSExpClustering D m)
    (v : OSHilbert D.B) :
    (∀ t : NNReal, osTransfer D t v = v) ↔ v ∈ Submodule.span ℂ {osVacuum D} := by
  constructor
  · intro hfix
    set c : ℂ := ⟪osVacuum D, v⟫_ℂ with hc
    set w : OSHilbert D.B := v - c • osVacuum D with hw
    have hwo : ⟪osVacuum D, w⟫_ℂ = 0 := by
      rw [hw, inner_sub_right, inner_smul_right, inner_osVacuum_self, mul_one, sub_self]
    have hTw : osTransfer D 1 w = w := by
      rw [hw, map_sub, map_smul, hfix 1, osTransfer_vac]
    have hle := osTransfer_norm_le_of_orth hclust 1 w hwo
    rw [hTw] at hle
    have hexp : Real.exp (-m * ((1 : NNReal) : ℝ)) < 1 := by
      have hm := hclust.mass_pos
      calc Real.exp (-m * ((1 : NNReal) : ℝ)) < Real.exp 0 :=
            Real.exp_lt_exp.mpr (by simp only [NNReal.coe_one, mul_one]; linarith)
        _ = 1 := Real.exp_zero
    have hw0 : ‖w‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
      nlinarith
    have hz : v - c • osVacuum D = 0 := norm_eq_zero.mp hw0
    exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hz).symm⟩
  · intro hv t
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, osTransfer_vac]

/-! ## Spectrum of `T(t)` -/

variable (D)

/-- `T(t) = T(t/2)* T(t/2)` is non-negative in the C⋆-algebra order. -/
theorem osTransfer_nonneg (t : NNReal) : 0 ≤ osTransfer D t := by
  have h : osTransfer D t = star (osTransfer D (t / 2)) * osTransfer D (t / 2) := by
    rw [(osTransfer_isSelfAdjoint D (t / 2)).star_eq, ← osTransfer_add_mul, add_halves]
  rw [h]
  exact star_mul_self_nonneg _

/-- The projected operator `T(t) − P = (T(t/2) − P)* (T(t/2) − P)` is non-negative. -/
theorem projectedTransferC_osTransfer_nonneg (t : NNReal) :
    0 ≤ projectedTransferC (osTransfer D t) (osVacuum D) := by
  have h : projectedTransferC (osTransfer D t) (osVacuum D)
      = star (projectedTransferC (osTransfer D (t / 2)) (osVacuum D))
        * projectedTransferC (osTransfer D (t / 2)) (osVacuum D) := by
    rw [((osTransfer_vacuumTransferC D (t / 2)).projected_selfAdjoint).star_eq,
      projectedTransferC_osTransfer_mul, add_halves]
  rw [h]
  exact star_mul_self_nonneg _

/-- **The spectrum of `T(t)` is non-negative.** -/
theorem osTransfer_spectrum_nonneg (t : NNReal) :
    ∀ x ∈ spectrum ℝ (osTransfer D t), 0 ≤ x :=
  fun _ hx => by
    haveI := clm_nonnegSpectrumClass_real (OSHilbert D.B)
    exact spectrum_nonneg_of_nonneg (osTransfer_nonneg D t) hx

/-- Real spectral values of a bounded operator on a complex Hilbert space are
bounded by the operator norm. -/
theorem abs_le_norm_of_mem_spectrum_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {a : H →L[ℂ] H}
    (ha : IsSelfAdjoint a) {x : ℝ} (hx : x ∈ spectrum ℝ a) : |x| ≤ ‖a‖ := by
  have hc : (x : ℂ) ∈ spectrum ℂ a := (IsSelfAdjoint.coe_mem_spectrum_complex ha).mpr hx
  have h := spectrum.norm_le_norm_of_mem hc
  simpa using h

/-- Removing a nonzero idempotent `P` with `SP = PS = 0` can only remove the
spectral value `1`: off `1`, the resolvent of `S + P` is explicit. -/
theorem not_mem_spectrum_add_idempotent {L : Type*} [Ring L] [Algebra ℝ L] {S P : L}
    (hSP : S * P = 0) (hPS : P * S = 0) (hPP : P * P = P) (hP0 : P ≠ 0) {x : ℝ}
    (hx1 : x ≠ 1) (hx : x ∉ spectrum ℝ S) : x ∉ spectrum ℝ (S + P) := by
  rw [spectrum.notMem_iff] at hx
  obtain ⟨u, hu⟩ := hx
  set a : L := algebraMap ℝ L x with ha
  set R : L := ↑u⁻¹ with hR
  have h1 : (a - S) * R = 1 := by rw [← hu]; exact u.mul_inv
  have h2 : R * (a - S) = 1 := by rw [← hu]; exact u.inv_mul
  have haP : (a - S) * P = x • P := by
    rw [sub_mul, hSP, sub_zero, ha, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hPa : P * (a - S) = x • P := by
    rw [mul_sub, hPS, sub_zero, ha, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_smul] at haP
    apply hP0
    calc P = R * ((a - S) * P) := by rw [← mul_assoc, h2, one_mul]
      _ = 0 := by rw [haP, mul_zero]
  have hRP : R * P = x⁻¹ • P := by
    have h : R * ((a - S) * P) = P := by rw [← mul_assoc, h2, one_mul]
    rw [haP, mul_smul_comm] at h
    rw [← h, smul_smul, inv_mul_cancel₀ hx0, one_smul, h]
  have hPR : P * R = x⁻¹ • P := by
    have h : (P * (a - S)) * R = P := by rw [mul_assoc, h1, mul_one]
    rw [hPa, smul_mul_assoc] at h
    rw [← h, smul_smul, inv_mul_cancel₀ hx0, one_smul, h]
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  set c : ℝ := x⁻¹ / (x - 1) with hc
  have hcx : c * x - x⁻¹ - c = 0 := by
    rw [hc]; field_simp; ring
  have e : a - (S + P) = (a - S) - P := by abel
  refine spectrum.notMem_iff.mpr (spectrum.mem_resolventSet_iff.mp
    (spectrum.mem_resolventSet_of_left_right_inverse (b := R + c • P) (c := R + c • P) ?_ ?_))
  · rw [← ha, e, sub_mul, mul_add, mul_add, h1, mul_smul_comm, haP, hPR, mul_smul_comm, hPP]
    have h : c • x • P - (x⁻¹ • P + c • P) = (c * x - x⁻¹ - c) • P := by module
    rw [add_sub_assoc, h, hcx, zero_smul, add_zero]
  · rw [← ha, e, mul_sub, add_mul, add_mul, h2, smul_mul_assoc, hPa, hRP, smul_mul_assoc, hPP]
    have h : c • x • P - (x⁻¹ • P + c • P) = (c * x - x⁻¹ - c) • P := by module
    rw [add_sub_assoc, h, hcx, zero_smul, add_zero]

theorem vacuumProjectionC_osVacuum_ne_zero : vacuumProjectionC (osVacuum D) ≠ 0 := by
  intro h
  have h1 : vacuumProjectionC (osVacuum D) (osVacuum D) = osVacuum D := by
    rw [vacuumProjectionC_apply, inner_osVacuum_self, one_smul]
  rw [h, ContinuousLinearMap.zero_apply] at h1
  have h2 := osVacuum_norm D
  rw [← h1, norm_zero] at h2
  exact zero_ne_one h2

variable {D}

/-- The spectrum of the projected transfer operator lies in `[0, e^{-mt}]`. -/
theorem projectedTransferC_spectrum_subset (hclust : OSExpClustering D m) (t : NNReal) :
    spectrum ℝ (projectedTransferC (osTransfer D t) (osVacuum D))
      ⊆ Set.Icc 0 (Real.exp (-m * (t : ℝ))) := by
  haveI := osHilbert_nontrivial D
  haveI := clm_nonnegSpectrumClass_real (OSHilbert D.B)
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg (projectedTransferC_osTransfer_nonneg D t) hx, ?_⟩
  exact (le_abs_self x).trans ((abs_le_norm_of_mem_spectrum_real
    (osTransfer_vacuumTransferC D t).projected_selfAdjoint hx).trans
    (osTransfer_projected_norm_le hclust t))

/-- **Spectral gap of the transfer operator.**  For `t > 0`,
`spec T(t) ⊆ {1} ∪ [0, e^{-mt}]`, and the vacuum-projected operator has spectrum
in `[0, e^{-mt}]`. -/
theorem osTransfer_spectrum_subset_gap (hclust : OSExpClustering D m) (t : NNReal)
    (_ht : 0 < (t : ℝ)) :
    spectrum ℝ (osTransfer D t) ⊆ {1} ∪ Set.Icc 0 (Real.exp (-m * (t : ℝ)))
      ∧ spectrum ℝ (projectedTransferC (osTransfer D t) (osVacuum D))
          ⊆ Set.Icc 0 (Real.exp (-m * (t : ℝ))) := by
  refine ⟨?_, projectedTransferC_spectrum_subset hclust t⟩
  intro x hx
  by_cases hx1 : x = 1
  · exact Or.inl hx1
  · right
    refine projectedTransferC_spectrum_subset hclust t ?_
    by_contra hns
    set S := projectedTransferC (osTransfer D t) (osVacuum D) with hS
    set P := vacuumProjectionC (osVacuum D) with hP
    have hPP : P * P = P := by
      ext v
      simp only [hP, ContinuousLinearMap.mul_apply, vacuumProjectionC_apply, inner_smul_right,
        inner_osVacuum_self, mul_one]
    have hSP : S * P = 0 := by
      ext v
      simp only [hS, hP, ContinuousLinearMap.mul_apply, vacuumProjectionC_apply,
        projectedTransferC_apply, map_smul, osTransfer_vac,
        inner_osVacuum_self, one_smul, sub_self, smul_zero, ContinuousLinearMap.zero_apply]
    have hPS : P * S = 0 := by
      ext v
      simp only [hS, hP, ContinuousLinearMap.mul_apply, vacuumProjectionC_apply,
        inner_osVacuum_projected, zero_smul, ContinuousLinearMap.zero_apply]
    have hT : osTransfer D t = S + P := by
      rw [hS, projectedTransferC, sub_add_cancel]
    have := not_mem_spectrum_add_idempotent hSP hPS hPP (vacuumProjectionC_osVacuum_ne_zero D)
      hx1 hns
    rw [← hT] at this
    exact this hx

/-! ## The generator -/

variable (D)

/-- **The domain of the Hamiltonian**: vectors whose orbit under the transfer
semigroup has a right derivative at `t = 0`. -/
noncomputable def osHamDomain : Submodule ℂ (OSHilbert D.B) where
  carrier := {v | ∃ w : OSHilbert D.B,
    HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal v) (-w) (Set.Ici 0) 0}
  zero_mem' := ⟨0, by
    simp only [map_zero, neg_zero]
    exact hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : OSHilbert D.B)⟩
  add_mem' := by
    rintro v₁ v₂ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩
    refine ⟨w₁ + w₂, ?_⟩
    have h := h₁.add h₂
    rw [← neg_add] at h
    exact h.congr (fun t _ => by simp [map_add]) (by simp [map_add])
  smul_mem' := by
    rintro c v ⟨w, h⟩
    refine ⟨c • w, ?_⟩
    have h' := h.const_smul c
    rw [smul_neg] at h'
    exact h'.congr (fun t _ => by simp [map_smul]) (by simp [map_smul])

theorem mem_osHamDomain {v : OSHilbert D.B} :
    v ∈ osHamDomain D ↔ ∃ w : OSHilbert D.B,
      HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal v) (-w) (Set.Ici 0) 0 := Iff.rfl

/-- The right derivative at `0` of an orbit is unique. -/
theorem osHam_deriv_unique {v w₁ w₂ : OSHilbert D.B}
    (h₁ : HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal v) (-w₁) (Set.Ici 0) 0)
    (h₂ : HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal v) (-w₂) (Set.Ici 0) 0) :
    w₁ = w₂ :=
  neg_injective ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h₁ h₂)

/-- The value of the Hamiltonian, before linearity is established. -/
noncomputable def osHamFun (v : osHamDomain D) : OSHilbert D.B := Classical.choose v.2

theorem osHamFun_spec (v : osHamDomain D) :
    HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal (v : OSHilbert D.B))
      (-osHamFun D v) (Set.Ici 0) 0 := Classical.choose_spec v.2

/-- **The Hamiltonian** `H = −d/dt T(t)|_{t = 0⁺}` on its natural domain. -/
noncomputable def osHam : osHamDomain D →ₗ[ℂ] OSHilbert D.B where
  toFun := osHamFun D
  map_add' v₁ v₂ := by
    refine osHam_deriv_unique D (osHamFun_spec D (v₁ + v₂)) ?_
    have h := (osHamFun_spec D v₁).add (osHamFun_spec D v₂)
    rw [← neg_add] at h
    exact h.congr (fun t _ => by simp [map_add]) (by simp [map_add])
  map_smul' c v := by
    refine osHam_deriv_unique D (osHamFun_spec D (c • v)) ?_
    have h := (osHamFun_spec D v).const_smul c
    rw [smul_neg] at h
    exact h.congr (fun t _ => by simp [map_smul]) (by simp [map_smul])

/-- The defining property of the Hamiltonian. -/
theorem osHam_hasDerivWithinAt (v : osHamDomain D) :
    HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal (v : OSHilbert D.B))
      (-osHam D v) (Set.Ici 0) 0 := osHamFun_spec D v

/-- A right derivative of the orbit identifies the Hamiltonian. -/
theorem osHam_eq_of_hasDerivWithinAt (v : osHamDomain D) {w : OSHilbert D.B}
    (h : HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal (v : OSHilbert D.B))
      (-w) (Set.Ici 0) 0) : osHam D v = w :=
  osHam_deriv_unique D (osHam_hasDerivWithinAt D v) h

theorem osVacuum_mem_osHamDomain : osVacuum D ∈ osHamDomain D :=
  ⟨0, by
    simp only [osTransfer_vac, neg_zero]
    exact hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (osVacuum D)⟩

/-- **The vacuum has zero energy.** -/
theorem osHam_vacuum : osHam D ⟨osVacuum D, osVacuum_mem_osHamDomain D⟩ = 0 := by
  refine osHam_eq_of_hasDerivWithinAt D _ ?_
  simp only [osTransfer_vac, neg_zero]
  exact hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (osVacuum D)

/-- **Symmetry of the Hamiltonian.** -/
theorem osHam_symm (u v : osHamDomain D) :
    ⟪(u : OSHilbert D.B), osHam D v⟫_ℂ = ⟪osHam D u, (v : OSHilbert D.B)⟫_ℂ := by
  have hu := osHam_hasDerivWithinAt D u
  have hv := osHam_hasDerivWithinAt D v
  have h1 := (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (u : OSHilbert D.B)).inner ℂ hv
  have h2 := hu.inner ℂ (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (v : OSHilbert D.B))
  have h2' : HasDerivWithinAt
      (fun t : ℝ => ⟪(u : OSHilbert D.B), osTransfer D t.toNNReal (v : OSHilbert D.B)⟫_ℂ)
      (⟪osTransfer D (0 : ℝ).toNNReal (u : OSHilbert D.B), (0 : OSHilbert D.B)⟫_ℂ
        + ⟪-osHam D u, (v : OSHilbert D.B)⟫_ℂ) (Set.Ici 0) 0 :=
    h2.congr (fun t _ => (osTransfer_inner_symm D _ _ _).symm)
      (osTransfer_inner_symm D _ _ _).symm
  have h := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2'
  simp only [inner_neg_right, inner_neg_left, inner_zero_left, inner_zero_right, add_zero,
    zero_add] at h
  exact neg_injective h

/-- A real function with a right derivative at `0` that does not exceed its
initial value has a non-positive right derivative. -/
theorem deriv_nonpos_of_le_initial {g : ℝ → ℝ} {g' : ℝ}
    (h : HasDerivWithinAt g g' (Set.Ici 0) 0) (hg : ∀ t : ℝ, 0 < t → g t ≤ g 0) : g' ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_diff_left] at h
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg t ht)) (by simpa using ht.le)

/-- **Decay of an orbit bounds the energy from below.**  If
`‖T(t) v‖ ≤ e^{-ct} ‖v‖` for all `t ≥ 0`, then `c ‖v‖² ≤ Re ⟨v, H v⟩`. -/
theorem osHam_re_ge_of_decay (v : osHamDomain D) (c : ℝ)
    (h : ∀ t : NNReal, ‖osTransfer D t (v : OSHilbert D.B)‖
      ≤ Real.exp (-c * (t : ℝ)) * ‖(v : OSHilbert D.B)‖) :
    c * ‖(v : OSHilbert D.B)‖ ^ 2 ≤ (⟪(v : OSHilbert D.B), osHam D v⟫_ℂ).re := by
  set x : OSHilbert D.B := (v : OSHilbert D.B) with hx
  have hv := osHam_hasDerivWithinAt D v
  have h1 := (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) x).inner ℂ hv
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-c * t) * ‖x‖ ^ 2) (-c * ‖x‖ ^ 2) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp).mul_const (‖x‖ ^ 2)
    simpa using this
  have h4 := h2.sub h3.hasDerivWithinAt
  have hle := deriv_nonpos_of_le_initial h4 (fun t ht => by
    have h0 : (⟪x, osTransfer D (0 : ℝ).toNNReal x⟫_ℂ).re = ‖x‖ ^ 2 := by
      simp only [Real.toNNReal_zero, osTransfer_zero, ContinuousLinearMap.one_apply]
      exact re_inner_self_C x
    have ht' : (⟪x, osTransfer D t.toNNReal x⟫_ℂ).re
        ≤ Real.exp (-c * t) * ‖x‖ ^ 2 := by
      rw [inner_osTransfer_self, re_inner_self_C]
      have hb := h (t.toNNReal / 2)
      have hcoe : ((t.toNNReal / 2 : NNReal) : ℝ) = t / 2 := by
        rw [NNReal.coe_div, Real.coe_toNNReal t ht.le]; rfl
      rw [hcoe] at hb
      have hsq : (Real.exp (-c * (t / 2)) * ‖x‖) ^ 2 = Real.exp (-c * t) * ‖x‖ ^ 2 := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        congr 2
        ring
      rw [← hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    simp only [Function.comp_apply, Complex.reCLM_apply, Pi.sub_apply, mul_zero,
      Real.exp_zero, one_mul]
    rw [h0]
    linarith)
  simp only [Complex.reCLM_apply, inner_neg_right, inner_zero_left, add_zero, Complex.neg_re]
    at hle
  linarith

/-- **Non-negativity of the Hamiltonian** (and reality of its quadratic form). -/
theorem osHam_nonneg (v : osHamDomain D) :
    0 ≤ (⟪(v : OSHilbert D.B), osHam D v⟫_ℂ).re
      ∧ (⟪(v : OSHilbert D.B), osHam D v⟫_ℂ).im = 0 := by
  constructor
  · have h := osHam_re_ge_of_decay D v 0 (fun t => by
      simpa using norm_osTransfer_apply_le D t (v : OSHilbert D.B))
    simpa using h
  · have h := osHam_symm D v v
    exact Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans h.symm)

variable {D}

/-- **Spectral gap of the Hamiltonian, quadratic-form version**: on the domain
vectors orthogonal to the vacuum, `H ≥ m`. -/
theorem osHam_spectral_gap_form (hclust : OSExpClustering D m) (v : osHamDomain D)
    (hv : ⟪osVacuum D, (v : OSHilbert D.B)⟫_ℂ = 0) :
    m * ‖(v : OSHilbert D.B)‖ ^ 2 ≤ (⟪(v : OSHilbert D.B), osHam D v⟫_ℂ).re :=
  osHam_re_ge_of_decay D v m (fun t => osTransfer_norm_le_of_orth hclust t _ hv)

/-- Complex version of the gap estimate: for every `z : ℂ`,
`(m + Re z) ‖v‖ ≤ ‖H v + z v‖` on domain vectors orthogonal to the vacuum. -/
theorem osHam_add_smul_norm_lower_bound (hclust : OSExpClustering D m) (z : ℂ)
    (v : osHamDomain D) (hv : ⟪osVacuum D, (v : OSHilbert D.B)⟫_ℂ = 0) :
    (m + z.re) * ‖(v : OSHilbert D.B)‖ ≤ ‖osHam D v + z • (v : OSHilbert D.B)‖ := by
  set x : OSHilbert D.B := (v : OSHilbert D.B) with hx
  have hgap := osHam_spectral_gap_form hclust v hv
  have hre : (⟪x, osHam D v + z • x⟫_ℂ).re
      = (⟪x, osHam D v⟫_ℂ).re + z.re * ‖x‖ ^ 2 := by
    rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      im_inner_self_C, re_inner_self_C, mul_zero, sub_zero]
  have hcs : (⟪x, osHam D v + z • x⟫_ℂ).re ≤ ‖x‖ * ‖osHam D v + z • x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hmain : (m + z.re) * ‖x‖ ^ 2 ≤ ‖x‖ * ‖osHam D v + z • x‖ := by
    rw [hre] at hcs
    rw [← hx] at hgap
    linarith
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · by_contra hlt
    push_neg at hlt
    nlinarith

/-- **Spectral gap of the Hamiltonian, norm version**: for real `λ < m`,
`(m − λ) ‖v‖ ≤ ‖H v − λ v‖` on domain vectors orthogonal to the vacuum.  So
`H − λ` is bounded below there, and `λ` is not in the approximate point spectrum
of `H` restricted to `Ω^⊥`. -/
theorem osHam_gap_norm_lower_bound (hclust : OSExpClustering D m) {lam : ℝ} (_hlam : lam < m)
    (v : osHamDomain D) (hv : ⟪osVacuum D, (v : OSHilbert D.B)⟫_ℂ = 0) :
    (m - lam) * ‖(v : OSHilbert D.B)‖
      ≤ ‖osHam D v - (lam : ℂ) • (v : OSHilbert D.B)‖ := by
  have h := osHam_add_smul_norm_lower_bound hclust (-(lam : ℂ)) v hv
  simpa [sub_eq_add_neg] using h

/-- **No eigenvalue in the gap**: the only eigenvalue of `H` below `m` is `0`. -/
theorem osHam_no_eigenvalue_in_gap (hclust : OSExpClustering D m) {lam : ℝ} (hlam : lam < m)
    (hlam0 : lam ≠ 0) (v : osHamDomain D)
    (hev : osHam D v = (lam : ℂ) • (v : OSHilbert D.B)) : (v : OSHilbert D.B) = 0 := by
  have hsym := osHam_symm D ⟨osVacuum D, osVacuum_mem_osHamDomain D⟩ v
  rw [osHam_vacuum, inner_zero_left, hev, inner_smul_right] at hsym
  have hv : ⟪osVacuum D, (v : OSHilbert D.B)⟫_ℂ = 0 := by
    rcases mul_eq_zero.mp hsym with h | h
    · exact absurd (Complex.ofReal_eq_zero.mp h) hlam0
    · exact h
  have h := osHam_gap_norm_lower_bound hclust hlam v hv
  rw [hev, sub_self, norm_zero] at h
  have hpos : 0 < m - lam := sub_pos.mpr hlam
  have hn : ‖(v : OSHilbert D.B)‖ = 0 := by
    by_contra hne
    have : 0 < ‖(v : OSHilbert D.B)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact norm_eq_zero.mp hn

/-! ## The Laplace-transform resolvent -/

variable (D)

/-- The integrand of the Laplace transform of the projected semigroup. -/
noncomputable def osResolventIntegrand (z : ℂ) (v : OSHilbert D.B) (t : ℝ) : OSHilbert D.B :=
  Complex.exp (-z * (t : ℂ)) • projectedTransferC (osTransfer D t.toNNReal) (osVacuum D) v

theorem osResolventIntegrand_continuous (z : ℂ) (v : OSHilbert D.B) :
    Continuous (osResolventIntegrand D z v) := by
  unfold osResolventIntegrand
  refine Continuous.smul (by fun_prop) ?_
  simp only [projectedTransferC_apply]
  exact ((osTransfer_strong_continuous D v).comp continuous_real_toNNReal).sub continuous_const

theorem osResolventIntegrand_zero (z : ℂ) (v : OSHilbert D.B) :
    osResolventIntegrand D z v 0 = v - ⟪osVacuum D, v⟫_ℂ • osVacuum D := by
  simp [osResolventIntegrand, osTransfer_zero]

variable {D}

theorem norm_osResolventIntegrand_le (hclust : OSExpClustering D m) (z : ℂ)
    (v : OSHilbert D.B) {t : ℝ} (ht : 0 ≤ t) :
    ‖osResolventIntegrand D z v t‖ ≤ Real.exp (-(z.re + m) * t) * ‖v‖ := by
  unfold osResolventIntegrand
  rw [norm_smul, Complex.norm_exp]
  have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
  have h2 := norm_projected_apply_le hclust t.toNNReal v
  rw [Real.coe_toNNReal t ht] at h2
  rw [h1]
  calc Real.exp (-z.re * t) * ‖projectedTransferC (osTransfer D t.toNNReal) (osVacuum D) v‖
      ≤ Real.exp (-z.re * t) * (Real.exp (-m * t) * ‖v‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (-(z.re + m) * t) * ‖v‖ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem osResolventIntegrand_integrableOn (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : OSHilbert D.B) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (osResolventIntegrand D z v) (Set.Ioi a) := by
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-(z.re + m) * t) * ‖v‖) (Set.Ioi a) :=
    (integrableOn_exp_mul_Ioi (by linarith) a).mul_const _
  refine Integrable.mono' hg (osResolventIntegrand_continuous D z v).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht =>
    norm_osResolventIntegrand_le hclust z v (ha.trans (le_of_lt ht)))

/-- The Laplace transform as a linear map (for `Re z > −m`). -/
noncomputable def osResolventLin (hclust : OSExpClustering D m) {z : ℂ} (hz : -m < z.re) :
    OSHilbert D.B →ₗ[ℂ] OSHilbert D.B where
  toFun v := ∫ t in Set.Ioi (0 : ℝ), osResolventIntegrand D z v t
  map_add' v w := by
    rw [← integral_add (osResolventIntegrand_integrableOn hclust hz v le_rfl)
      (osResolventIntegrand_integrableOn hclust hz w le_rfl)]
    congr 1
    funext t
    unfold osResolventIntegrand
    rw [map_add, smul_add]
  map_smul' c v := by
    rw [RingHom.id_apply, ← integral_smul]
    congr 1
    funext t
    unfold osResolventIntegrand
    rw [map_smul, smul_comm]

theorem norm_osResolventLin_le (hclust : OSExpClustering D m) {z : ℂ} (hz : -m < z.re)
    (v : OSHilbert D.B) : ‖osResolventLin hclust hz v‖ ≤ 1 / (z.re + m) * ‖v‖ := by
  have hb : 0 < z.re + m := by linarith
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-(z.re + m) * t) * ‖v‖) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).mul_const _
  have h1 : ‖∫ t in Set.Ioi (0 : ℝ), osResolventIntegrand D z v t‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(z.re + m) * t) * ‖v‖ :=
    norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun t ht => norm_osResolventIntegrand_le hclust z v (le_of_lt ht)))
  have h2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(z.re + m) * t) * ‖v‖
      = 1 / (z.re + m) * ‖v‖ := by
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) 0]
    congr 1
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  exact h1.trans h2.le

variable (D)

/-- **The Laplace-transform resolvent** of the vacuum-projected semigroup,
`R(z) v = ∫₀^∞ e^{-zt} (T(t) − P) v dt`, a bounded operator for `Re z > −m`
(and, by convention, `0` otherwise). -/
noncomputable def osProjectedResolvent (hclust : OSExpClustering D m) (z : ℂ) :
    OSHilbert D.B →L[ℂ] OSHilbert D.B :=
  if hz : -m < z.re then
    (osResolventLin hclust hz).mkContinuous (1 / (z.re + m)) (norm_osResolventLin_le hclust hz)
  else 0

variable {D}

theorem osProjectedResolvent_apply (hclust : OSExpClustering D m) {z : ℂ} (hz : -m < z.re)
    (v : OSHilbert D.B) :
    osProjectedResolvent D hclust z v
      = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ))
          • projectedTransferC (osTransfer D t.toNNReal) (osVacuum D) v := by
  rw [osProjectedResolvent, dif_pos hz]
  rfl

theorem osProjectedResolvent_apply' (hclust : OSExpClustering D m) {z : ℂ} (hz : -m < z.re)
    (v : OSHilbert D.B) :
    osProjectedResolvent D hclust z v = ∫ t in Set.Ioi (0 : ℝ), osResolventIntegrand D z v t :=
  osProjectedResolvent_apply hclust hz v

/-- **Resolvent bound**: `‖R(z)‖ ≤ 1 / (Re z + m)` on `Re z > −m`. -/
theorem osProjectedResolvent_norm_le (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) : ‖osProjectedResolvent D hclust z‖ ≤ 1 / (z.re + m) := by
  rw [osProjectedResolvent, dif_pos hz]
  exact LinearMap.mkContinuous_norm_le _ (by
    have : 0 < z.re + m := by linarith
    positivity) _

/-- The resolvent maps into the orthogonal complement of the vacuum. -/
theorem inner_osVacuum_osProjectedResolvent (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : OSHilbert D.B) :
    ⟪osVacuum D, osProjectedResolvent D hclust z v⟫_ℂ = 0 := by
  rw [osProjectedResolvent_apply' hclust hz,
    ← integral_inner (osResolventIntegrand_integrableOn hclust hz v le_rfl)]
  have h0 : ∀ t : ℝ, ⟪osVacuum D, osResolventIntegrand D z v t⟫_ℂ = 0 := fun t => by
    unfold osResolventIntegrand
    rw [inner_smul_right, inner_osVacuum_projected, mul_zero]
  simp only [h0, integral_zero]

/-- **Semigroup action on the resolvent**: for `h ≥ 0`,
`T(h) R(z) v = e^{zh} (R(z) v − ∫₀^h e^{-zs} (T(s) − P) v ds)`. -/
theorem osTransfer_osProjectedResolvent (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : OSHilbert D.B) {h : ℝ} (hh : 0 ≤ h) :
    osTransfer D h.toNNReal (osProjectedResolvent D hclust z v)
      = Complex.exp (z * (h : ℂ)) • (osProjectedResolvent D hclust z v
          - ∫ s in (0 : ℝ)..h, osResolventIntegrand D z v s) := by
  rw [osProjectedResolvent_apply' hclust hz]
  have hint0 := osResolventIntegrand_integrableOn hclust hz v (le_refl (0 : ℝ))
  have hinth := osResolventIntegrand_integrableOn hclust hz v hh
  have e1 : osTransfer D h.toNNReal (∫ t in Set.Ioi (0 : ℝ), osResolventIntegrand D z v t)
      = ∫ t in Set.Ioi (0 : ℝ), osTransfer D h.toNNReal (osResolventIntegrand D z v t) :=
    ((osTransfer D h.toNNReal).integral_comp_comm hint0).symm
  have e2 : ∫ t in Set.Ioi (0 : ℝ), osTransfer D h.toNNReal (osResolventIntegrand D z v t)
      = ∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (z * (h : ℂ)) • osResolventIntegrand D z v (t + h) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    simp only [osResolventIntegrand]
    rw [map_smul, osTransfer_projected_apply, ← Real.toNNReal_add hh ht0, smul_smul,
      ← Complex.exp_add, add_comm h t]
    congr 2
    push_cast
    ring
  have e3 : ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (z * (h : ℂ)) • osResolventIntegrand D z v (t + h)
      = Complex.exp (z * (h : ℂ)) • ∫ t in Set.Ioi h, osResolventIntegrand D z v t := by
    rw [integral_smul]
    congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun t => (Set.Ioi h).indicator
        (osResolventIntegrand D z v) t) h]
    congr 1
    funext t
    simp only [Set.indicator, Set.mem_Ioi, lt_add_iff_pos_left]
  have e4 := intervalIntegral.integral_interval_add_Ioi hint0 hinth
  rw [e1, e2, e3, ← e4, add_sub_cancel_left]

/-- **The resolvent maps into the domain of the Hamiltonian**, with explicit
right derivative: `−d/dt T(t) R(z) v |_{0⁺} = (v − ⟨Ω, v⟩ Ω) − z R(z) v`. -/
theorem osProjectedResolvent_hasDerivWithinAt (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : OSHilbert D.B) :
    HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal (osProjectedResolvent D hclust z v))
      (-((v - ⟪osVacuum D, v⟫_ℂ • osVacuum D) - z • osProjectedResolvent D hclust z v))
      (Set.Ici 0) 0 := by
  haveI := osHilbert_isScalarTower D.B
  set Rv := osProjectedResolvent D hclust z v with hRv
  have hc : HasDerivAt (fun h : ℝ => Complex.exp (z * (h : ℂ))) z 0 := by
    have h1 : HasDerivAt (fun h : ℝ => z * (h : ℂ)) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul z
    simpa using h1.cexp
  have hF : HasDerivAt (fun h : ℝ => Rv - ∫ s in (0 : ℝ)..h, osResolventIntegrand D z v s)
      (-(osResolventIntegrand D z v 0)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) Rv).sub
      ((osResolventIntegrand_continuous D z v).integral_hasStrictDerivAt 0 0).hasDerivAt
  have hG := hc.smul hF
  have hval : Complex.exp (z * ((0 : ℝ) : ℂ)) • (-(osResolventIntegrand D z v 0))
        + z • (Rv - ∫ s in (0 : ℝ)..0, osResolventIntegrand D z v s)
      = -((v - ⟪osVacuum D, v⟫_ℂ • osVacuum D) - z • Rv) := by
    rw [osResolventIntegrand_zero, intervalIntegral.integral_same, sub_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    abel
  rw [hval] at hG
  exact hG.hasDerivWithinAt.congr
    (fun h hh => osTransfer_osProjectedResolvent hclust hz v hh)
    (osTransfer_osProjectedResolvent hclust hz v le_rfl)

/-- The resolvent maps every vector into the domain of the Hamiltonian. -/
theorem osProjectedResolvent_mem_osHamDomain_all (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : OSHilbert D.B) :
    osProjectedResolvent D hclust z v ∈ osHamDomain D :=
  ⟨_, osProjectedResolvent_hasDerivWithinAt hclust hz v⟩

/-- **The resolvent maps `Ω^⊥` into the domain of the Hamiltonian.** -/
theorem osProjectedResolvent_mem_osHamDomain (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : OSHilbert D.B) (_hv : ⟪osVacuum D, v⟫_ℂ = 0) :
    osProjectedResolvent D hclust z v ∈ osHamDomain D :=
  osProjectedResolvent_mem_osHamDomain_all hclust hz v

/-- `(H + z) R(z) v = v − ⟨Ω, v⟩ Ω` for every `v`. -/
theorem osHam_osProjectedResolvent (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : OSHilbert D.B) :
    osHam D ⟨osProjectedResolvent D hclust z v,
        osProjectedResolvent_mem_osHamDomain_all hclust hz v⟩
      + z • osProjectedResolvent D hclust z v = v - ⟪osVacuum D, v⟫_ℂ • osVacuum D := by
  rw [osHam_eq_of_hasDerivWithinAt D _ (osProjectedResolvent_hasDerivWithinAt hclust hz v)]
  abel

/-- **Right inverse**: `(H + z) R(z) v = v` for `v ⊥ Ω`, `Re z > −m`. -/
theorem osProjectedResolvent_right_inv (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : OSHilbert D.B) (hv : ⟪osVacuum D, v⟫_ℂ = 0) :
    osHam D ⟨osProjectedResolvent D hclust z v,
        osProjectedResolvent_mem_osHamDomain hclust hz v hv⟩
      + z • osProjectedResolvent D hclust z v = v := by
  have h := osHam_osProjectedResolvent hclust hz v
  rw [hv, zero_smul, sub_zero] at h
  exact h

/-- The vacuum component of `H v` vanishes. -/
theorem inner_osVacuum_osHam (v : osHamDomain D) : ⟪osVacuum D, osHam D v⟫_ℂ = 0 := by
  have h := osHam_symm D ⟨osVacuum D, osVacuum_mem_osHamDomain D⟩ v
  rw [osHam_vacuum, inner_zero_left] at h
  exact h

/-- **Left inverse**: `R(z) (H + z) v = v` for domain vectors `v ⊥ Ω`, `Re z > −m`. -/
theorem osProjectedResolvent_left_inv (hclust : OSExpClustering D m) {z : ℂ}
    (hz : -m < z.re) (v : osHamDomain D) (hv : ⟪osVacuum D, (v : OSHilbert D.B)⟫_ℂ = 0) :
    osProjectedResolvent D hclust z (osHam D v + z • (v : OSHilbert D.B))
      = (v : OSHilbert D.B) := by
  set y : OSHilbert D.B := osHam D v + z • (v : OSHilbert D.B) with hy
  have hyo : ⟪osVacuum D, y⟫_ℂ = 0 := by
    rw [hy, inner_add_right, inner_smul_right, inner_osVacuum_osHam, hv, mul_zero, add_zero]
  set u : osHamDomain D := ⟨osProjectedResolvent D hclust z y,
    osProjectedResolvent_mem_osHamDomain hclust hz y hyo⟩ with hu
  have hright : osHam D u + z • (u : OSHilbert D.B) = y :=
    osProjectedResolvent_right_inv hclust hz y hyo
  have hwo : ⟪osVacuum D, ((u - v : osHamDomain D) : OSHilbert D.B)⟫_ℂ = 0 := by
    rw [Submodule.coe_sub, inner_sub_right, hv, sub_zero]
    exact inner_osVacuum_osProjectedResolvent hclust hz y
  have hzero : osHam D (u - v) + z • ((u - v : osHamDomain D) : OSHilbert D.B) = 0 := by
    rw [map_sub, Submodule.coe_sub, smul_sub]
    have : osHam D u - osHam D v + (z • (u : OSHilbert D.B) - z • (v : OSHilbert D.B))
        = (osHam D u + z • (u : OSHilbert D.B)) - y := by rw [hy]; abel
    rw [this, hright, sub_self]
  have hlb := osHam_add_smul_norm_lower_bound hclust z (u - v) hwo
  rw [hzero, norm_zero] at hlb
  have hpos : 0 < m + z.re := by linarith
  have hn : ‖((u - v : osHamDomain D) : OSHilbert D.B)‖ = 0 := by
    by_contra hne
    have : 0 < ‖((u - v : osHamDomain D) : OSHilbert D.B)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  have hsub := norm_eq_zero.mp hn
  rw [Submodule.coe_sub, sub_eq_zero] at hsub
  exact hsub

end YangMills.OS
