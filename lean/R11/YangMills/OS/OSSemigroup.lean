/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under the GNU Affero General Public License v3.0
as described in the file LICENSE.
Authors: Lluis Eriksson

M5 surgical formalization, Layer 2: the contractive self-adjoint transfer
semigroup on the OS Hilbert space.
-/

import Mathlib
import YangMills.OS.OSHilbertSpace
import YangMills.OS.SharpBridge

/-!
# The OS transfer semigroup

## What this module proves

`OSData` bundles an OS form `B` on a complex vector space `A`, a unit vacuum, and
a positive-time translation semigroup `shift : ℝ≥0 → (A →ₗ[ℂ] A)` that is
symmetric for `B`, fixes the vacuum, grows at most subexponentially along every
orbit (`os0_growth`, the OS0-type input) and is weakly continuous.

From that data alone:

* `OSData.shift_maps_nullSpace` — translations preserve the null space
  (symmetry + semigroup law + Cauchy–Schwarz; no growth bound);
* `OSData.iterated_cauchy_schwarz`, `OSData.shift_contraction` — the
  Osterwalder–Schrader repeated Cauchy–Schwarz argument (Glimm–Jaffe Thm 6.1.3):
  translations are contractions for the OS seminorm;
* `osTransfer D t` — the induced bounded operator on `OSHilbert D.B`, with the
  semigroup law, `‖T(t)‖ ≤ 1`, self-adjointness, positivity, vacuum invariance,
  strong continuity, injectivity and dense range;
* `osTransfer_vacuumTransferC` — `T(t)` with the vacuum is a `VacuumTransferC`
  in the sense of `YangMills.OS.SharpBridge`, and `connCorrC_osTransfer`
  identifies that module's connected correlator with the truncated form;
* `vacuum_unique_of_cluster` — the cluster property of the form forces the
  `T`-invariant vectors to be exactly the vacuum line.

`twoLevelData` is a non-vacuity witness: an explicit `OSData` with a nontrivial
shift satisfying every hypothesis, including the cluster property.

## What this module does NOT prove

No generator (Hamiltonian), no spectral condition beyond what contractivity and
positivity give, no fields, no Lorentz covariance, no Wightman axioms.  Nothing
here constructs Yang–Mills Schwinger functions or verifies any `OSData` field
for them: reflection positivity, the growth bound, continuity and clustering are
carried as hypotheses.  No continuum limit.  M4/M5/Clay remain OPEN.

The expected axiom list is `[propext, Classical.choice, Quot.sound]`.
-/

namespace YangMills.OS

open scoped InnerProductSpace
open Filter Topology

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A]

/-! ## Sufficient conditions for the growth hypothesis -/

/-- A polynomial bound on the OS seminorm along an orbit implies the
subexponential growth bound used by `OSData.os0_growth`. -/
theorem os0_growth_of_poly_bound (B : OSSesquilinearForm A) (shift : NNReal → (A →ₗ[ℂ] A))
    (t : NNReal) (f : A) (C : ℝ) (k : ℕ)
    (h : ∀ n : ℕ, (B.form (shift (n • t) f) (shift (n • t) f)).re ≤ C * ((n : ℝ) + 1) ^ k) :
    ∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, ∀ n : ℕ,
      ‖osEmbed B (shift (n • t) f)‖ ≤ C' * (1 + ε) ^ n := by
  intro ε hε
  have h1ε : (1 : ℝ) < 1 + ε := by linarith
  obtain ⟨M, hM⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k h1ε).bddAbove_range
  refine ⟨(1 + |C|) * (M * (1 + ε)), fun n => ?_⟩
  set x := ‖osEmbed B (shift (n • t) f)‖ with hx
  set p : ℝ := ((n : ℝ) + 1) ^ k with hp
  have hp1 : 1 ≤ p := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hpM : p ≤ M * (1 + ε) * (1 + ε) ^ n := by
    have hn := hM ⟨n + 1, rfl⟩
    simp only at hn
    rw [div_le_iff₀ (by positivity)] at hn
    push_cast at hn
    rw [pow_succ] at hn
    rw [hp]
    linarith
  have hxsq : x ^ 2 ≤ C * p := by
    rw [hx, osEmbed_norm_sq]
    exact h n
  have hx1 : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1), norm_nonneg (osEmbed B (shift (n • t) f))]
  have hCp : C * p ≤ |C| * p := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hstep : x ≤ (1 + |C|) * p := by nlinarith [abs_nonneg C]
  calc x ≤ (1 + |C|) * p := hstep
    _ ≤ (1 + |C|) * (M * (1 + ε) * (1 + ε) ^ n) :=
        mul_le_mul_of_nonneg_left hpM (by positivity)
    _ = (1 + |C|) * (M * (1 + ε)) * (1 + ε) ^ n := by ring

/-- A uniform bound on the OS seminorm along an orbit implies the
subexponential growth bound used by `OSData.os0_growth`. -/
theorem os0_growth_of_bounded (B : OSSesquilinearForm A) (shift : NNReal → (A →ₗ[ℂ] A))
    (t : NNReal) (f : A)
    (h : ∃ M : ℝ, ∀ n : ℕ, (B.form (shift (n • t) f) (shift (n • t) f)).re ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, ∀ n : ℕ,
      ‖osEmbed B (shift (n • t) f)‖ ≤ C' * (1 + ε) ^ n := by
  obtain ⟨M, hM⟩ := h
  exact os0_growth_of_poly_bound B shift t f M 0 (fun n => by simpa using hM n)

/-! ## The data -/

/-- Osterwalder–Schrader data: a reflection-positive form, a unit vacuum, and a
symmetric positive-time translation semigroup with subexponential orbit growth
and weak continuity. -/
structure OSData (A : Type*) [AddCommGroup A] [Module ℂ A] where
  /-- The reflection-positive form. -/
  B : OSSesquilinearForm A
  /-- The vacuum vector (the constant observable `1`). -/
  vac : A
  /-- The vacuum is normalized. -/
  vac_norm : B.form vac vac = 1
  /-- Positive-time translations. -/
  shift : NNReal → (A →ₗ[ℂ] A)
  /-- Translation by zero is the identity. -/
  shift_zero : shift 0 = LinearMap.id
  /-- The semigroup law. -/
  shift_add : ∀ s t, shift (s + t) = (shift s).comp (shift t)
  /-- The vacuum is translation invariant. -/
  shift_vac : ∀ t, shift t vac = vac
  /-- Translations are symmetric for the form (time-reflection symmetry). -/
  shift_symm : ∀ t f g, B.form (shift t f) g = B.form f (shift t g)
  /-- Subexponential growth of every discrete orbit (OS0-type bound). -/
  os0_growth : ∀ (t : NNReal) (f : A), ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    ‖osEmbed B (shift (n • t) f)‖ ≤ C * (1 + ε) ^ n
  /-- Weak continuity in Euclidean time. -/
  time_cont : ∀ f g, Continuous (fun t : NNReal => B.form f (shift t g))

namespace OSData

variable (D : OSData A)

theorem shift_add_apply (s t : NNReal) (f : A) :
    D.shift (s + t) f = D.shift s (D.shift t f) := by
  rw [D.shift_add]; rfl

/-- Symmetry moves both translations to one side. -/
theorem form_shift_shift (s t : NNReal) (f g : A) :
    D.B.form (D.shift s f) (D.shift t g) = D.B.form f (D.shift (s + t) g) := by
  rw [D.shift_symm, ← D.shift_add_apply]

/-- **Translations preserve the null space.**  Uses only symmetry, the semigroup
law and Cauchy–Schwarz — no growth bound. -/
theorem shift_maps_nullSpace {t : NNReal} {f : A} (hf : f ∈ osNullSpace D.B) :
    D.shift t f ∈ osNullSpace D.B := by
  rw [mem_osNullSpace, D.form_shift_shift]
  exact D.B.form_eq_zero_of_self_eq_zero hf _

/-- One Cauchy–Schwarz step: `‖S_t f‖² ≤ ‖f‖ · ‖S_{2t} f‖`. -/
theorem norm_sq_shift_le (t : NNReal) (f : A) :
    ‖osEmbed D.B (D.shift t f)‖ ^ 2
      ≤ ‖osEmbed D.B f‖ * ‖osEmbed D.B (D.shift ((2 : ℕ) • t) f)‖ := by
  rw [osEmbed_norm_sq, D.form_shift_shift, two_nsmul]
  exact (Complex.re_le_norm _).trans (norm_form_le D.B f _)

/-- **Repeated Cauchy–Schwarz**:
`‖S_t f‖^(2^k) ≤ ‖f‖^(2^k − 1) · ‖S_{2^k t} f‖`. -/
theorem iterated_cauchy_schwarz (t : NNReal) (f : A) (k : ℕ) :
    ‖osEmbed D.B (D.shift t f)‖ ^ (2 ^ k)
      ≤ ‖osEmbed D.B f‖ ^ (2 ^ k - 1) * ‖osEmbed D.B (D.shift ((2 ^ k) • t) f)‖ := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
      have h1 := D.norm_sq_shift_le t f
      have h2 := ih ((2 : ℕ) • t)
      have hexp : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
        have := Nat.one_le_two_pow (n := k)
        rw [pow_succ]
        omega
      have hsm : (2 ^ k) • ((2 : ℕ) • t) = (2 ^ (k + 1)) • t := by
        rw [smul_smul, pow_succ]
      calc ‖osEmbed D.B (D.shift t f)‖ ^ (2 ^ (k + 1))
          = (‖osEmbed D.B (D.shift t f)‖ ^ 2) ^ (2 ^ k) := by rw [← pow_mul, pow_succ']
        _ ≤ (‖osEmbed D.B f‖ * ‖osEmbed D.B (D.shift ((2 : ℕ) • t) f)‖) ^ (2 ^ k) :=
            pow_le_pow_left₀ (sq_nonneg _) h1 _
        _ = ‖osEmbed D.B f‖ ^ (2 ^ k)
              * ‖osEmbed D.B (D.shift ((2 : ℕ) • t) f)‖ ^ (2 ^ k) := mul_pow _ _ _
        _ ≤ ‖osEmbed D.B f‖ ^ (2 ^ k) * (‖osEmbed D.B f‖ ^ (2 ^ k - 1)
              * ‖osEmbed D.B (D.shift ((2 ^ k) • ((2 : ℕ) • t)) f)‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ‖osEmbed D.B f‖ ^ (2 ^ (k + 1) - 1)
              * ‖osEmbed D.B (D.shift ((2 ^ (k + 1)) • t) f)‖ := by
            rw [← mul_assoc, ← pow_add, hexp, hsm]

/-- **The OS contraction theorem**: positive-time translations do not increase
the OS seminorm.  Repeated Cauchy–Schwarz pushes the translation out to time
`2^k t`, where the subexponential growth bound kills it. -/
theorem shift_contraction (t : NNReal) (f : A) :
    ‖osEmbed D.B (D.shift t f)‖ ≤ ‖osEmbed D.B f‖ := by
  by_contra hlt
  push_neg at hlt
  set a := ‖osEmbed D.B (D.shift t f)‖ with ha
  set n := ‖osEmbed D.B f‖ with hn
  rcases eq_or_lt_of_le (norm_nonneg (osEmbed D.B f)) with h0 | hpos
  · -- `f` is null, hence so is its translate
    have hf : f ∈ osNullSpace D.B := (osEmbed_eq_zero_iff D.B).mp (norm_eq_zero.mp h0.symm)
    have hz : osEmbed D.B (D.shift t f) = 0 :=
      (osEmbed_eq_zero_iff D.B).mpr (D.shift_maps_nullSpace hf)
    have hn0 : n = 0 := h0.symm
    rw [ha, hz, norm_zero] at hlt
    linarith
  · rw [← hn] at hpos
    set m : ℝ := (a + n) / 2 with hm
    have hnm : n < m := by rw [hm]; linarith
    have hma : m < a := by rw [hm]; linarith
    have hmpos : 0 < m := hpos.trans hnm
    have hε : 0 < m / n - 1 := by
      rw [sub_pos, one_lt_div hpos]; exact hnm
    obtain ⟨C, hC⟩ := D.os0_growth t f (m / n - 1) hε
    have hq : 1 < a / m := by rw [one_lt_div hmpos]; exact hma
    have hT : Tendsto (fun k : ℕ => (a / m) ^ (2 ^ k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hq).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨k, hk⟩ := (hT.eventually_gt_atTop (C / n)).exists
    have hics := D.iterated_cauchy_schwarz t f k
    have hgr := hC (2 ^ k)
    rw [show (1 : ℝ) + (m / n - 1) = m / n by ring] at hgr
    rw [← ha, ← hn] at hics
    have hN : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
    have hmain : n * a ^ (2 ^ k) ≤ C * m ^ (2 ^ k) := by
      calc n * a ^ (2 ^ k)
          ≤ n * (n ^ (2 ^ k - 1) * ‖osEmbed D.B (D.shift ((2 ^ k) • t) f)‖) :=
            mul_le_mul_of_nonneg_left hics hpos.le
        _ ≤ n * (n ^ (2 ^ k - 1) * (C * (m / n) ^ (2 ^ k))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgr (by positivity)) hpos.le
        _ = C * ((m / n) ^ (2 ^ k) * n ^ (2 ^ k - 1 + 1)) := by
            rw [pow_succ]; ring
        _ = C * m ^ (2 ^ k) := by
            rw [hN, ← mul_pow, div_mul_cancel₀ _ hpos.ne']
    have hle : (a / m) ^ (2 ^ k) ≤ C / n := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hpos]
      linarith
    exact absurd hk (not_lt.mpr hle)

/-! ## The transfer operator on the pre-Hilbert quotient -/

/-- The translation descended to `A ⧸ osNullSpace`. -/
def preTransferLin (t : NNReal) : OSPreHilbert D.B →ₗ[ℂ] OSPreHilbert D.B :=
  (osNullSpace D.B).mapQ (osNullSpace D.B) (D.shift t) (fun _ hf => D.shift_maps_nullSpace hf)

theorem preTransferLin_osQuot (t : NNReal) (f : A) :
    D.preTransferLin t (osQuot D.B f) = osQuot D.B (D.shift t f) := rfl

/-- The descended translation as a contraction into the completion. -/
noncomputable def preTransfer (t : NNReal) : OSPreHilbert D.B →L[ℂ] OSHilbert D.B :=
  LinearMap.mkContinuous
    ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := OSPreHilbert D.B)).toLinearMap
      ∘ₗ D.preTransferLin t) 1 (by
    intro x
    obtain ⟨f, rfl⟩ := osQuot_surjective D.B x
    rw [one_mul]
    calc ‖((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := OSPreHilbert D.B)).toLinearMap
            ∘ₗ D.preTransferLin t) (osQuot D.B f)‖
        = ‖osEmbed D.B (D.shift t f)‖ := rfl
      _ ≤ ‖osEmbed D.B f‖ := D.shift_contraction t f
      _ = ‖osQuot D.B f‖ := by rw [osEmbed_apply, UniformSpace.Completion.norm_coe])

theorem preTransfer_osQuot (t : NNReal) (f : A) :
    D.preTransfer t (osQuot D.B f) = osEmbed D.B (D.shift t f) := rfl

end OSData

/-! ## The transfer semigroup on the OS Hilbert space -/

variable (D : OSData A)

/-- **The OS transfer operator** `T(t)`: the unique continuous extension of the
translation `shift t` from the dense image of `A` to the OS Hilbert space. -/
noncomputable def osTransfer (t : NNReal) : OSHilbert D.B →L[ℂ] OSHilbert D.B :=
  (D.preTransfer t).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := OSPreHilbert D.B))

@[simp] theorem osTransfer_embed (t : NNReal) (f : A) :
    osTransfer D t (osEmbed D.B f) = osEmbed D.B (D.shift t f) := by
  have hd : DenseRange (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := OSPreHilbert D.B)) :=
    UniformSpace.Completion.denseRange_coe
  have hu : IsUniformInducing
      (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := OSPreHilbert D.B)) :=
    UniformSpace.Completion.isUniformInducing_coe _
  exact ContinuousLinearMap.extend_eq (D.preTransfer t) hd hu (osQuot D.B f)

/-- Matrix elements of the transfer operator are the translated form. -/
theorem inner_osTransfer_embed (t : NNReal) (f g : A) :
    ⟪osEmbed D.B f, osTransfer D t (osEmbed D.B g)⟫_ℂ = D.B.form f (D.shift t g) := by
  rw [osTransfer_embed, osEmbed_inner]

theorem osTransfer_zero : osTransfer D 0 = 1 := by
  refine osHilbert_clm_ext D.B fun f => ?_
  rw [osTransfer_embed, D.shift_zero]
  rfl

/-- The semigroup law. -/
theorem osTransfer_add (s t : NNReal) :
    osTransfer D (s + t) = (osTransfer D s).comp (osTransfer D t) := by
  refine osHilbert_clm_ext D.B fun f => ?_
  rw [ContinuousLinearMap.comp_apply, osTransfer_embed, osTransfer_embed, osTransfer_embed,
    D.shift_add_apply]

theorem osTransfer_add_mul (s t : NNReal) :
    osTransfer D (s + t) = osTransfer D s * osTransfer D t :=
  osTransfer_add D s t

theorem osTransfer_add_apply (s t : NNReal) (v : OSHilbert D.B) :
    osTransfer D (s + t) v = osTransfer D s (osTransfer D t v) := by
  rw [osTransfer_add]; rfl

/-- Powers of the transfer operator are the transfer operator at multiples. -/
theorem osTransfer_pow (t : NNReal) (n : ℕ) : osTransfer D t ^ n = osTransfer D (n • t) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, osTransfer_zero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, osTransfer_add_mul]

/-- Pointwise contractivity. -/
theorem norm_osTransfer_apply_le (t : NNReal) (v : OSHilbert D.B) :
    ‖osTransfer D t v‖ ≤ ‖v‖ := by
  refine (osEmbed_denseRange D.B).induction_on v
    (isClosed_le ((osTransfer D t).continuous.norm) continuous_norm) fun f => ?_
  rw [osTransfer_embed]
  exact D.shift_contraction t f

/-- **Contractivity**: `‖T(t)‖ ≤ 1`. -/
theorem osTransfer_norm_le_one (t : NNReal) : ‖osTransfer D t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact norm_osTransfer_apply_le D t v

theorem dist_osTransfer_le (t : NNReal) (v w : OSHilbert D.B) :
    dist (osTransfer D t v) (osTransfer D t w) ≤ dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_osTransfer_apply_le D t _

/-- Symmetry of `T(t)` for the inner product. -/
theorem osTransfer_inner_symm (t : NNReal) (v w : OSHilbert D.B) :
    ⟪osTransfer D t v, w⟫_ℂ = ⟪v, osTransfer D t w⟫_ℂ := by
  refine (osEmbed_denseRange D.B).induction_on₂ (p := fun v w : OSHilbert D.B =>
      ⟪osTransfer D t v, w⟫_ℂ = ⟪v, osTransfer D t w⟫_ℂ) ?_ ?_ v w
  · exact isClosed_eq
      (((osTransfer D t).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((osTransfer D t).continuous.comp continuous_snd))
  · intro f g
    rw [osTransfer_embed, osTransfer_embed, osEmbed_inner, osEmbed_inner, D.shift_symm]

/-- **Self-adjointness** of `T(t)`. -/
theorem osTransfer_isSelfAdjoint (t : NNReal) : IsSelfAdjoint (osTransfer D t) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun v w =>
    osTransfer_inner_symm D t v w

/-- `⟪v, T(t) v⟫ = ⟪T(t/2) v, T(t/2) v⟫`. -/
theorem inner_osTransfer_self (t : NNReal) (v : OSHilbert D.B) :
    ⟪v, osTransfer D t v⟫_ℂ = ⟪osTransfer D (t / 2) v, osTransfer D (t / 2) v⟫_ℂ := by
  have h : osTransfer D t v = osTransfer D (t / 2) (osTransfer D (t / 2) v) := by
    rw [← osTransfer_add_apply, add_halves]
  rw [h, ← osTransfer_inner_symm]

/-- **Positivity** of `T(t)`, via `T(t) = T(t/2)²`. -/
theorem osTransfer_pos (t : NNReal) (v : OSHilbert D.B) :
    0 ≤ (⟪v, osTransfer D t v⟫_ℂ).re ∧ (⟪v, osTransfer D t v⟫_ℂ).im = 0 := by
  rw [inner_osTransfer_self]
  exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩

/-! ## The vacuum -/

/-- The vacuum vector of the OS Hilbert space. -/
noncomputable def osVacuum : OSHilbert D.B := osEmbed D.B D.vac

theorem osVacuum_norm : ‖osVacuum D‖ = 1 := by
  rw [osVacuum, osEmbed_norm, D.vac_norm]
  simp

theorem osTransfer_vac (t : NNReal) : osTransfer D t (osVacuum D) = osVacuum D := by
  rw [osVacuum, osTransfer_embed, D.shift_vac]

/-- **The bridge to `SharpBridge`**: each `T(t)` is a transfer operator with a
vacuum in the sense of O-1c. -/
theorem osTransfer_vacuumTransferC (t : NNReal) :
    VacuumTransferC (osTransfer D t) (osVacuum D) :=
  ⟨osTransfer_isSelfAdjoint D t, osVacuum_norm D, osTransfer_vac D t⟩

/-- `SharpBridge`'s connected correlator of `T(t)` at an embedded observable is
the truncated translated form. -/
theorem connCorrC_osTransfer (t : NNReal) (f : A) (n : ℕ) :
    connCorrC (osTransfer D t) (osVacuum D) (osEmbed D.B f) n
      = D.B.form f (D.shift (n • t) f) - D.B.form f D.vac * D.B.form D.vac f := by
  rw [connCorrC, osTransfer_pow, inner_osTransfer_embed, osVacuum, osEmbed_inner, osEmbed_inner]

/-! ## Strong continuity -/

/-- Norm continuity of the orbit of an embedded observable, from weak
continuity of the form. -/
theorem continuous_osEmbed_shift (f : A) :
    Continuous (fun t : NNReal => osEmbed D.B (D.shift t f)) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hF := D.time_cont f f
  set G : NNReal → ℝ := fun t =>
    (D.B.form f (D.shift (t + t) f)).re - 2 * (D.B.form f (D.shift (t + s) f)).re
      + (D.B.form f (D.shift (s + s) f)).re with hG
  have hGc : Continuous G :=
    ((Complex.continuous_re.comp (hF.comp (continuous_id.add continuous_id))).sub
      (continuous_const.mul
        (Complex.continuous_re.comp (hF.comp (continuous_id.add continuous_const))))).add
      continuous_const
  have hGs : G s = 0 := by simp only [hG]; ring
  have hsq : ∀ t : NNReal,
      ‖osEmbed D.B (D.shift t f) - osEmbed D.B (D.shift s f)‖ ^ 2 = G t := by
    intro t
    rw [norm_sub_sq (𝕜 := ℂ), osEmbed_norm_sq, osEmbed_norm_sq, osEmbed_inner,
      D.form_shift_shift, D.form_shift_shift, D.form_shift_shift]
    rfl
  have hnorm : ∀ t : NNReal,
      ‖osEmbed D.B (D.shift t f) - osEmbed D.B (D.shift s f)‖ = Real.sqrt (G t) := by
    intro t
    rw [← hsq t, Real.sqrt_sq (norm_nonneg _)]
  have hlim : Tendsto (fun t => Real.sqrt (G t)) (𝓝 s) (𝓝 0) := by
    have h := (Real.continuous_sqrt.comp hGc).tendsto s
    simp only [Function.comp_apply, hGs, Real.sqrt_zero] at h
    exact h
  exact hlim.congr fun t => (hnorm t).symm

/-- **Strong continuity** of the transfer semigroup: density of the embedded
observables plus the uniform bound `‖T(t)‖ ≤ 1`. -/
theorem osTransfer_strong_continuous (v : OSHilbert D.B) :
    Continuous (fun t : NNReal => osTransfer D t v) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (osEmbed_denseRange D.B) v (ε / 3) (by positivity)
  have hc := Metric.tendsto_nhds.mp ((continuous_osEmbed_shift D f).tendsto s) (ε / 3)
    (by positivity)
  filter_upwards [hc] with t ht
  have h1 : dist (osTransfer D t v) (osTransfer D t (osEmbed D.B f)) < ε / 3 :=
    (dist_osTransfer_le D t _ _).trans_lt hf
  have h3 : dist (osTransfer D s (osEmbed D.B f)) (osTransfer D s v) < ε / 3 := by
    rw [dist_comm]
    exact (dist_osTransfer_le D s _ _).trans_lt hf
  have h2 : dist (osTransfer D t (osEmbed D.B f)) (osTransfer D s (osEmbed D.B f)) < ε / 3 := by
    rw [osTransfer_embed, osTransfer_embed]
    exact ht
  calc dist (osTransfer D t v) (osTransfer D s v)
      ≤ dist (osTransfer D t v) (osTransfer D t (osEmbed D.B f))
        + dist (osTransfer D t (osEmbed D.B f)) (osTransfer D s (osEmbed D.B f))
        + dist (osTransfer D s (osEmbed D.B f)) (osTransfer D s v) := dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-! ## Injectivity and dense range -/

/-- If `T(u) v = 0` then `T(u/2) v = 0`. -/
theorem osTransfer_half_eq_zero {u : NNReal} {v : OSHilbert D.B}
    (h : osTransfer D u v = 0) : osTransfer D (u / 2) v = 0 := by
  have h2 := inner_osTransfer_self D u v
  rw [h, inner_zero_right] at h2
  exact inner_self_eq_zero.mp h2.symm

/-- The kernel of `T(t)` is trivial: dyadic halving plus strong continuity at `0`. -/
theorem osTransfer_eq_zero {t : NNReal} {v : OSHilbert D.B}
    (h : osTransfer D t v = 0) : v = 0 := by
  have hk : ∀ k : ℕ, osTransfer D (t / 2 ^ k) v = 0 := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
        have := osTransfer_half_eq_zero D ih
        rwa [div_div, ← pow_succ] at this
  have hlim : Tendsto (fun k : ℕ => t / 2 ^ k) atTop (𝓝 0) := by
    have h2 : (2⁻¹ : NNReal) < 1 := inv_lt_one_of_one_lt₀ one_lt_two
    have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2).const_mul t
    simpa [div_eq_mul_inv, inv_pow] using this
  have h1 : Tendsto (fun k : ℕ => osTransfer D (t / 2 ^ k) v) atTop (𝓝 (osTransfer D 0 v)) :=
    ((osTransfer_strong_continuous D v).tendsto 0).comp hlim
  have h2 : Tendsto (fun k : ℕ => osTransfer D (t / 2 ^ k) v) atTop (𝓝 0) := by
    simp only [hk]
    exact tendsto_const_nhds
  have h0 := tendsto_nhds_unique h1 h2
  rwa [osTransfer_zero] at h0

/-- **Injectivity** of every `T(t)`. -/
theorem osTransfer_injective (t : NNReal) : Function.Injective (osTransfer D t) :=
  (injective_iff_map_eq_zero (osTransfer D t)).mpr fun _ h => osTransfer_eq_zero D h

/-- **Dense range** of every `T(t)`: for a self-adjoint operator,
`(range T)ᗮ = ker T = 0`. -/
theorem osTransfer_denseRange (t : NNReal) : DenseRange (osTransfer D t) := by
  have hperp : (LinearMap.range (osTransfer D t : OSHilbert D.B →ₗ[ℂ] OSHilbert D.B))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have h := hw (osTransfer D t (osTransfer D t w)) ⟨osTransfer D t w, rfl⟩
    rw [osTransfer_inner_symm] at h
    exact osTransfer_eq_zero D (inner_self_eq_zero.mp h)
  have htop := Submodule.topologicalClosure_eq_top_iff.mpr hperp
  have hd := (Submodule.dense_iff_topologicalClosure_eq_top).mpr htop
  rw [LinearMap.coe_range] at hd
  exact hd

/-! ## Clustering ⟹ uniqueness of the vacuum -/

/-- **Time-clustering ⟹ unique `T`-invariant vector** (temporal analogue only; OS4 proper concerns spatial translations).  If the form clusters,
`B(f, S_t g) → B(f, Ω) B(Ω, g)` as `t → ∞`, then the vectors fixed by the whole
transfer semigroup are exactly the multiples of the vacuum. -/
theorem vacuum_unique_of_cluster
    (hcl : ∀ f g, Tendsto (fun t : NNReal => D.B.form f (D.shift t g)) atTop
      (𝓝 (D.B.form f D.vac * D.B.form D.vac g)))
    (v : OSHilbert D.B) :
    (∀ t : NNReal, osTransfer D t v = v) ↔ v ∈ Submodule.span ℂ {osVacuum D} := by
  constructor
  · intro hfix
    set c : ℂ := ⟪osVacuum D, v⟫_ℂ with hc
    -- the key identity, tested against every embedded observable
    have key : ∀ f : A, ⟪osEmbed D.B f, v⟫_ℂ - D.B.form f D.vac * c = 0 := by
      intro f
      rw [← norm_le_zero_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      set N := ‖osEmbed D.B f‖ with hN
      have hNnn : 0 ≤ N := norm_nonneg _
      set δ : ℝ := ε / (2 * N + 1) with hδ
      have hδpos : 0 < δ := by rw [hδ]; positivity
      obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp (osEmbed_denseRange D.B) v δ hδpos
      rw [dist_eq_norm] at hg
      obtain ⟨t, ht⟩ := (Metric.tendsto_nhds.mp (hcl f g) δ hδpos).exists
      rw [dist_eq_norm] at ht
      have hTsub : osTransfer D t (v - osEmbed D.B g) = v - osEmbed D.B (D.shift t g) := by
        rw [map_sub, hfix t, osTransfer_embed]
      have hdecomp : ⟪osEmbed D.B f, v⟫_ℂ - D.B.form f D.vac * c
          = ⟪osEmbed D.B f, osTransfer D t (v - osEmbed D.B g)⟫_ℂ
            + (D.B.form f (D.shift t g) - D.B.form f D.vac * D.B.form D.vac g)
            - ⟪osEmbed D.B f, osVacuum D⟫_ℂ * ⟪osVacuum D, v - osEmbed D.B g⟫_ℂ := by
        rw [hTsub, inner_sub_right, inner_sub_right, osEmbed_inner, ← hc]
        simp only [osVacuum, osEmbed_inner]
        ring
      have e1 : ‖⟪osEmbed D.B f, osTransfer D t (v - osEmbed D.B g)⟫_ℂ‖ ≤ N * δ := by
        calc ‖⟪osEmbed D.B f, osTransfer D t (v - osEmbed D.B g)⟫_ℂ‖
            ≤ N * ‖osTransfer D t (v - osEmbed D.B g)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
          _ ≤ N * δ := mul_le_mul_of_nonneg_left
              ((norm_osTransfer_apply_le D t _).trans hg.le) hNnn
      have e3 : ‖⟪osEmbed D.B f, osVacuum D⟫_ℂ * ⟪osVacuum D, v - osEmbed D.B g⟫_ℂ‖
          ≤ N * δ := by
        have a1 : ‖⟪osEmbed D.B f, osVacuum D⟫_ℂ‖ ≤ N := by
          have := norm_inner_le_norm (𝕜 := ℂ) (osEmbed D.B f) (osVacuum D)
          rwa [osVacuum_norm, mul_one] at this
        have a2 : ‖⟪osVacuum D, v - osEmbed D.B g⟫_ℂ‖ ≤ δ := by
          have := norm_inner_le_norm (𝕜 := ℂ) (osVacuum D) (v - osEmbed D.B g)
          rw [osVacuum_norm, one_mul] at this
          exact this.trans hg.le
        rw [norm_mul]
        exact mul_le_mul a1 a2 (norm_nonneg _) hNnn
      have hsum : N * δ + δ + N * δ = ε := by
        rw [hδ]; field_simp; ring
      rw [hdecomp]
      calc _ ≤ ‖⟪osEmbed D.B f, osTransfer D t (v - osEmbed D.B g)⟫_ℂ
              + (D.B.form f (D.shift t g) - D.B.form f D.vac * D.B.form D.vac g)‖
            + ‖⟪osEmbed D.B f, osVacuum D⟫_ℂ * ⟪osVacuum D, v - osEmbed D.B g⟫_ℂ‖ :=
            norm_sub_le _ _
        _ ≤ ‖⟪osEmbed D.B f, osTransfer D t (v - osEmbed D.B g)⟫_ℂ‖
            + ‖D.B.form f (D.shift t g) - D.B.form f D.vac * D.B.form D.vac g‖
            + ‖⟪osEmbed D.B f, osVacuum D⟫_ℂ * ⟪osVacuum D, v - osEmbed D.B g⟫_ℂ‖ :=
            add_le_add_left (norm_add_le _ _) _
        _ ≤ N * δ + δ + N * δ := add_le_add (add_le_add e1 ht.le) e3
        _ = ε := hsum
    have hzero : v - c • osVacuum D = 0 := by
      refine eq_zero_of_forall_inner_osEmbed D.B fun f => ?_
      rw [inner_sub_right, inner_smul_right]
      have hk := key f
      have hfv : ⟪osEmbed D.B f, osVacuum D⟫_ℂ = D.B.form f D.vac := by
        rw [osVacuum, osEmbed_inner]
      rw [hfv]
      linear_combination hk
    exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hzero).symm⟩
  · intro hv t
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, osTransfer_vac]

/-! ## Non-vacuity: an explicit two-level system -/

/-- The standard Hermitian form on `ℂ × ℂ`. -/
noncomputable def twoLevelForm : OSSesquilinearForm (ℂ × ℂ) where
  form f g := starRingEnd ℂ f.1 * g.1 + starRingEnd ℂ f.2 * g.2
  map_add_left f g h := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul_left c f g := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]; ring
  map_add_right f g h := by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul_right c f g := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  conj_symm f g := by
    simp only [map_add, map_mul, Complex.conj_conj]; ring
  pos_re f := by
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_self_nonneg f.1.re, mul_self_nonneg f.1.im, mul_self_nonneg f.2.re,
      mul_self_nonneg f.2.im]

@[simp] theorem twoLevelForm_form (f g : ℂ × ℂ) :
    twoLevelForm.form f g = starRingEnd ℂ f.1 * g.1 + starRingEnd ℂ f.2 * g.2 := rfl

/-- The damped translation `(a, b) ↦ (a, e^{-mt} b)`. -/
noncomputable def twoLevelShift (m : ℝ) (t : NNReal) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prodMap LinearMap.id (((Real.exp (-(m * (t : ℝ))) : ℝ) : ℂ) • LinearMap.id)

@[simp] theorem twoLevelShift_apply (m : ℝ) (t : NNReal) (f : ℂ × ℂ) :
    twoLevelShift m t f = (f.1, ((Real.exp (-(m * (t : ℝ))) : ℝ) : ℂ) * f.2) := rfl

theorem twoLevel_bounded {m : ℝ} (hm : 0 ≤ m) (s : NNReal) (f : ℂ × ℂ) :
    (twoLevelForm.form (twoLevelShift m s f) (twoLevelShift m s f)).re
      ≤ (twoLevelForm.form f f).re := by
  set e : ℝ := Real.exp (-(m * (s : ℝ))) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]
    have : 0 ≤ m * (s : ℝ) := mul_nonneg hm (NNReal.coe_nonneg _)
    linarith
  have he2 : e * e ≤ 1 := by nlinarith
  simp only [twoLevelForm_form, twoLevelShift_apply, map_mul, Complex.conj_ofReal,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  rw [← he]
  nlinarith [mul_nonneg (sub_nonneg.mpr he2)
    (add_nonneg (mul_self_nonneg f.2.re) (mul_self_nonneg f.2.im))]

/-- **Non-vacuity witness.**  A vacuum plus one excitation of mass `m ≥ 0`:
`shift t (a, b) = (a, e^{-mt} b)`.  Every field of `OSData` is discharged. -/
noncomputable def twoLevelData (m : ℝ) (hm : 0 ≤ m) : OSData (ℂ × ℂ) where
  B := twoLevelForm
  vac := (1, 0)
  vac_norm := by simp
  shift := twoLevelShift m
  shift_zero := by
    refine LinearMap.ext fun f => Prod.ext ?_ ?_ <;> simp
  shift_add s t := by
    refine LinearMap.ext fun f => Prod.ext ?_ ?_
    · simp
    · simp only [twoLevelShift_apply, LinearMap.coe_comp, Function.comp_apply, NNReal.coe_add]
      rw [mul_add, neg_add, Real.exp_add, Complex.ofReal_mul]
      ring
  shift_vac t := by
    refine Prod.ext ?_ ?_ <;> simp
  shift_symm t f g := by
    simp only [twoLevelForm_form, twoLevelShift_apply, map_mul, Complex.conj_ofReal]
    ring
  os0_growth t f :=
    os0_growth_of_bounded twoLevelForm (twoLevelShift m) t f
      ⟨(twoLevelForm.form f f).re, fun n => twoLevel_bounded hm _ f⟩
  time_cont f g := by
    simp only [twoLevelForm_form, twoLevelShift_apply]
    exact continuous_const.add (continuous_const.mul
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe).neg)).mul continuous_const))

@[simp] theorem twoLevelData_B (m : ℝ) (hm : 0 ≤ m) : (twoLevelData m hm).B = twoLevelForm := rfl

@[simp] theorem twoLevelData_shift (m : ℝ) (hm : 0 ≤ m) :
    (twoLevelData m hm).shift = twoLevelShift m := rfl

@[simp] theorem twoLevelData_vac (m : ℝ) (hm : 0 ≤ m) : (twoLevelData m hm).vac = (1, 0) := rfl

/-- The two-level system with a strictly positive mass clusters. -/
theorem twoLevelData_cluster {m : ℝ} (hm : 0 < m) (f g : ℂ × ℂ) :
    Tendsto (fun t : NNReal => (twoLevelData m hm.le).B.form f ((twoLevelData m hm.le).shift t g))
      atTop (𝓝 ((twoLevelData m hm.le).B.form f (twoLevelData m hm.le).vac
        * (twoLevelData m hm.le).B.form (twoLevelData m hm.le).vac g)) := by
  have hexp : Tendsto (fun t : NNReal => Real.exp (-(m * (t : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hm)
  have hexpC : Tendsto (fun t : NNReal => ((Real.exp (-(m * (t : ℝ))) : ℝ) : ℂ)) atTop
      (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp hexp
  have h := ((hexpC.mul_const g.2).const_mul (starRingEnd ℂ f.2)).const_add
    (starRingEnd ℂ f.1 * g.1)
  simp only [twoLevelData_B, twoLevelData_shift, twoLevelData_vac, twoLevelForm_form,
    twoLevelShift_apply]
  convert h using 2
  simp

/-- **Non-vacuity of the uniqueness theorem**: the massive two-level system has a
unique vacuum, by `vacuum_unique_of_cluster` with every hypothesis discharged. -/
theorem twoLevelData_vacuum_unique {m : ℝ} (hm : 0 < m)
    (v : OSHilbert (twoLevelData m hm.le).B) :
    (∀ t : NNReal, osTransfer (twoLevelData m hm.le) t v = v)
      ↔ v ∈ Submodule.span ℂ {osVacuum (twoLevelData m hm.le)} :=
  vacuum_unique_of_cluster _ (twoLevelData_cluster hm) v

/-- The two-level transfer operator is not the identity: the excited state is
genuinely damped, `⟪e₂, T(t) e₂⟫ = e^{-mt}`. -/
theorem twoLevelData_excited (m : ℝ) (hm : 0 ≤ m) (t : NNReal) :
    ⟪osEmbed (twoLevelData m hm).B (0, 1),
      osTransfer (twoLevelData m hm) t (osEmbed (twoLevelData m hm).B (0, 1))⟫_ℂ
      = ((Real.exp (-(m * (t : ℝ))) : ℝ) : ℂ) := by
  rw [inner_osTransfer_embed]
  simp

end YangMills.OS
