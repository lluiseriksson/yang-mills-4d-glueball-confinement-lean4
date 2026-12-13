/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under the GNU Affero General Public License v3.0
as described in the file LICENSE.
Authors: Lluis Eriksson

M5 surgical formalization, Layer 1: the Osterwalder–Schrader Hilbert space of
an abstract reflection-positive sesquilinear form.
-/

import Mathlib

/-!
# OS Hilbert space: null-space quotient and completion

## What this module proves

Given a complex vector space `A` (think: positive-time test functions /
Borchers sequences) and a Hermitian positive **semi**-definite sesquilinear form
`B` on it (think: `B(f, g) = S(Θf̄ ⊗ g)`, reflection positivity), this module
performs the first step of the Osterwalder–Schrader reconstruction in full:

* `OSSesquilinearForm` — the data, conjugate-linear in the first argument
  (Mathlib's `InnerProductSpace ℂ` convention);
* `OSSesquilinearForm.cauchy_schwarz` — Cauchy–Schwarz for a semi-definite form;
* `osNullSpace` — the null vectors form a submodule, and a vector is null iff it
  is `B`-orthogonal to everything (`mem_osNullSpace_iff_forall`);
* `OSPreHilbert B := A ⧸ osNullSpace B` — a genuine (positive-**definite**)
  inner-product space;
* `OSHilbert B` — its completion, a complex Hilbert space;
* `osEmbed B : A →ₗ[ℂ] OSHilbert B` — the canonical map, which computes the form
  (`osEmbed_inner`), has dense range (`osEmbed_denseRange`) and kernel exactly
  the null space (`osEmbed_eq_zero_iff`);
* `SchwingerPosData` — a concrete source of such forms: a Hermitian positive
  semi-definite kernel on a set `X` of positive-time configurations, acting on
  finitely supported functions `X →₀ ℂ`.

## What this module does NOT prove

It is abstract functional analysis.  Nothing here constructs a Yang–Mills
measure, proves reflection positivity of any Schwinger functions, takes a
continuum limit, or reconstructs Wightman fields.  The hypothesis "`B` is
positive semi-definite" *is* reflection positivity and is carried as data, not
derived.  M4/M5/Clay remain OPEN.

The expected axiom list is `[propext, Classical.choice, Quot.sound]`.
-/

namespace YangMills.OS

open scoped InnerProductSpace

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A]

/-! ## The form -/

/-- A Hermitian positive semi-definite sesquilinear form on a complex vector
space, conjugate-linear in the first argument and linear in the second. -/
structure OSSesquilinearForm (A : Type*) [AddCommGroup A] [Module ℂ A] where
  /-- The form itself. -/
  form : A → A → ℂ
  /-- Additivity in the first argument. -/
  map_add_left : ∀ f g h, form (f + g) h = form f h + form g h
  /-- Conjugate-homogeneity in the first argument. -/
  map_smul_left : ∀ (c : ℂ) (f g : A), form (c • f) g = starRingEnd ℂ c * form f g
  /-- Additivity in the second argument. -/
  map_add_right : ∀ f g h, form f (g + h) = form f g + form f h
  /-- Homogeneity in the second argument. -/
  map_smul_right : ∀ (c : ℂ) (f g : A), form f (c • g) = c * form f g
  /-- Hermitian symmetry. -/
  conj_symm : ∀ f g, starRingEnd ℂ (form f g) = form g f
  /-- Positive semi-definiteness (reflection positivity). -/
  pos_re : ∀ f, 0 ≤ (form f f).re

namespace OSSesquilinearForm

variable (B : OSSesquilinearForm A)

@[simp] theorem form_zero_left (g : A) : B.form 0 g = 0 := by
  simpa using B.map_smul_left 0 0 g

@[simp] theorem form_zero_right (f : A) : B.form f 0 = 0 := by
  simpa using B.map_smul_right 0 f 0

theorem form_neg_left (f g : A) : B.form (-f) g = -B.form f g := by
  simpa using B.map_smul_left (-1) f g

theorem form_neg_right (f g : A) : B.form f (-g) = -B.form f g := by
  simpa using B.map_smul_right (-1) f g

theorem form_sub_left (f g h : A) : B.form (f - g) h = B.form f h - B.form g h := by
  rw [sub_eq_add_neg, B.map_add_left, B.form_neg_left, sub_eq_add_neg]

theorem form_sub_right (f g h : A) : B.form f (g - h) = B.form f g - B.form f h := by
  rw [sub_eq_add_neg, B.map_add_right, B.form_neg_right, sub_eq_add_neg]

/-- Hermitian symmetry forces the diagonal to be real. -/
theorem form_self_im (f : A) : (B.form f f).im = 0 :=
  Complex.conj_eq_iff_im.mp (B.conj_symm f f)

/-- The diagonal of the form is its own real part. -/
theorem form_self_eq_re (f : A) : B.form f f = ((B.form f f).re : ℂ) :=
  Complex.ext (by simp) (by simp [B.form_self_im f])

theorem form_self_eq_zero_iff_re (f : A) : B.form f f = 0 ↔ (B.form f f).re = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; rw [B.form_self_eq_re f, h]; rfl

theorem norm_form_symm (f g : A) : ‖B.form g f‖ = ‖B.form f g‖ := by
  rw [← B.conj_symm f g, Complex.norm_conj]

/-- The form as a Mathlib semi-definite inner-product core (used only to import
Mathlib's Cauchy–Schwarz for semi-definite forms). -/
@[implicit_reducible]
def toPreCore : PreInnerProductSpace.Core ℂ A where
  inner := B.form
  conj_inner_symm x y := B.conj_symm y x
  re_inner_nonneg x := B.pos_re x
  add_left x y z := B.map_add_left x y z
  smul_left x y r := B.map_smul_left r x y

/-- **Cauchy–Schwarz** for a positive semi-definite Hermitian form. -/
theorem cauchy_schwarz (f g : A) :
    ‖B.form f g‖ ^ 2 ≤ (B.form f f).re * (B.form g g).re := by
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ A _ _ _ B.toPreCore f g
  change ‖B.form f g‖ * ‖B.form g f‖ ≤ (B.form f f).re * (B.form g g).re at h
  rw [B.norm_form_symm f g] at h
  rw [sq]
  exact h

/-- A null vector is orthogonal to everything (left slot). -/
theorem form_eq_zero_of_self_eq_zero {f : A} (hf : B.form f f = 0) (g : A) :
    B.form f g = 0 := by
  have h := B.cauchy_schwarz f g
  rw [hf, Complex.zero_re, zero_mul] at h
  have h0 : ‖B.form f g‖ = 0 := by
    have := sq_nonneg ‖B.form f g‖
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h this)
  exact norm_eq_zero.mp h0

/-- A null vector is orthogonal to everything (right slot). -/
theorem form_eq_zero_of_self_eq_zero_right {f : A} (hf : B.form f f = 0) (g : A) :
    B.form g f = 0 := by
  rw [← B.conj_symm f g, B.form_eq_zero_of_self_eq_zero hf g, map_zero]

end OSSesquilinearForm

/-! ## The null space -/

/-- The null space `{f | B(f, f) = 0}` of a positive semi-definite form.  It is a
submodule *because of* Cauchy–Schwarz. -/
def osNullSpace (B : OSSesquilinearForm A) : Submodule ℂ A where
  carrier := {f | B.form f f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq] at hf hg ⊢
    rw [B.map_add_left, B.map_add_right, B.map_add_right, hf, hg,
      B.form_eq_zero_of_self_eq_zero hf g, B.form_eq_zero_of_self_eq_zero hg f]
    simp
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_setOf_eq] at hf ⊢
    rw [B.map_smul_left, B.map_smul_right, hf]
    simp

variable (B : OSSesquilinearForm A)

@[simp] theorem mem_osNullSpace {f : A} : f ∈ osNullSpace B ↔ B.form f f = 0 := Iff.rfl

/-- A vector is null iff it is `B`-orthogonal to every vector. -/
theorem mem_osNullSpace_iff_forall {f : A} : f ∈ osNullSpace B ↔ ∀ g, B.form f g = 0 :=
  ⟨fun hf g => B.form_eq_zero_of_self_eq_zero hf g, fun h => h f⟩

/-- Right-slot version of `mem_osNullSpace_iff_forall`. -/
theorem mem_osNullSpace_iff_forall_right {f : A} :
    f ∈ osNullSpace B ↔ ∀ g, B.form g f = 0 :=
  ⟨fun hf g => B.form_eq_zero_of_self_eq_zero_right hf g, fun h => h f⟩

/-! ## The pre-Hilbert quotient -/

/-- The OS pre-Hilbert space `A ⧸ osNullSpace B`.  A `def`, not an `abbrev`, so
that it carries exactly the instances declared below. -/
def OSPreHilbert (B : OSSesquilinearForm A) : Type u := A ⧸ osNullSpace B

instance : AddCommGroup (OSPreHilbert B) :=
  inferInstanceAs (AddCommGroup (A ⧸ osNullSpace B))

instance : Module ℂ (OSPreHilbert B) :=
  inferInstanceAs (Module ℂ (A ⧸ osNullSpace B))

/-- The quotient map `A → A ⧸ osNullSpace B`. -/
def osQuot : A →ₗ[ℂ] OSPreHilbert B := (osNullSpace B).mkQ

theorem osQuot_surjective : Function.Surjective (osQuot B) :=
  Submodule.mkQ_surjective _

theorem osQuot_eq_zero_iff {f : A} : osQuot B f = 0 ↔ B.form f f = 0 :=
  Submodule.Quotient.mk_eq_zero (osNullSpace B)

/-- The form descended to the quotient. -/
def osInner (x y : OSPreHilbert B) : ℂ :=
  Quotient.liftOn₂' x y B.form (by
    intro a₁ a₂ b₁ b₂ h₁ h₂
    have h₁' : a₁ - b₁ ∈ osNullSpace B := (Submodule.quotientRel_def _).mp h₁
    have h₂' : a₂ - b₂ ∈ osNullSpace B := (Submodule.quotientRel_def _).mp h₂
    have e1 : B.form (a₁ - b₁) a₂ = 0 := B.form_eq_zero_of_self_eq_zero h₁' a₂
    have e2 : B.form b₁ (a₂ - b₂) = 0 := B.form_eq_zero_of_self_eq_zero_right h₂' b₁
    rw [B.form_sub_left] at e1
    rw [B.form_sub_right] at e2
    linear_combination e1 + e2)

@[simp] theorem osInner_osQuot (f g : A) : osInner B (osQuot B f) (osQuot B g) = B.form f g :=
  rfl

/-- The descended form is a positive-**definite** inner-product core. -/
@[implicit_reducible]
def osCore : InnerProductSpace.Core ℂ (OSPreHilbert B) where
  inner := osInner B
  conj_inner_symm x y := by
    obtain ⟨f, rfl⟩ := osQuot_surjective B x
    obtain ⟨g, rfl⟩ := osQuot_surjective B y
    exact B.conj_symm g f
  re_inner_nonneg x := by
    obtain ⟨f, rfl⟩ := osQuot_surjective B x
    exact B.pos_re f
  add_left x y z := by
    obtain ⟨f, rfl⟩ := osQuot_surjective B x
    obtain ⟨g, rfl⟩ := osQuot_surjective B y
    obtain ⟨h, rfl⟩ := osQuot_surjective B z
    rw [← map_add]
    exact B.map_add_left f g h
  smul_left x y r := by
    obtain ⟨f, rfl⟩ := osQuot_surjective B x
    obtain ⟨g, rfl⟩ := osQuot_surjective B y
    rw [← map_smul]
    exact B.map_smul_left r f g
  definite x hx := by
    obtain ⟨f, rfl⟩ := osQuot_surjective B x
    exact (osQuot_eq_zero_iff B).mpr hx

noncomputable instance : NormedAddCommGroup (OSPreHilbert B) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (OSPreHilbert B) _ _ _ (osCore B)

noncomputable instance : InnerProductSpace ℂ (OSPreHilbert B) :=
  InnerProductSpace.ofCore (osCore B).toCore

theorem osPreHilbert_inner (x y : OSPreHilbert B) : ⟪x, y⟫_ℂ = osInner B x y := rfl

theorem osQuot_inner (f g : A) : ⟪osQuot B f, osQuot B g⟫_ℂ = B.form f g := rfl

/-! ## The Hilbert space -/

/-- **The OS Hilbert space**: the completion of `A ⧸ osNullSpace B`. -/
abbrev OSHilbert (B : OSSesquilinearForm A) : Type u :=
  UniformSpace.Completion (OSPreHilbert B)

/-- The canonical linear map from the algebra of observables into the OS Hilbert
space: quotient by the null space, then embed into the completion. -/
noncomputable def osEmbed : A →ₗ[ℂ] OSHilbert B :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := OSPreHilbert B)).toLinearMap ∘ₗ osQuot B

theorem osEmbed_apply (f : A) :
    osEmbed B f = ((osQuot B f : OSPreHilbert B) : OSHilbert B) := rfl

/-- The embedding computes the form. -/
@[simp] theorem osEmbed_inner (f g : A) : ⟪osEmbed B f, osEmbed B g⟫_ℂ = B.form f g := by
  rw [osEmbed_apply, osEmbed_apply, UniformSpace.Completion.inner_coe]
  rfl

theorem osEmbed_norm_sq (f : A) : ‖osEmbed B f‖ ^ 2 = (B.form f f).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), osEmbed_inner]
  rfl

theorem osEmbed_norm (f : A) : ‖osEmbed B f‖ = Real.sqrt (B.form f f).re := by
  rw [← osEmbed_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz in Hilbert-norm form. -/
theorem norm_form_le (f g : A) : ‖B.form f g‖ ≤ ‖osEmbed B f‖ * ‖osEmbed B g‖ := by
  rw [← osEmbed_inner]
  exact norm_inner_le_norm (𝕜 := ℂ) _ _

/-- The image of `A` is dense in the OS Hilbert space. -/
theorem osEmbed_denseRange : DenseRange (osEmbed B) := by
  have h : Set.range (osEmbed B) = Set.range ((↑) : OSPreHilbert B → OSHilbert B) := by
    ext v
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨osQuot B f, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨f, rfl⟩ := osQuot_surjective B x
      exact ⟨f, rfl⟩
  rw [DenseRange, h]
  exact UniformSpace.Completion.denseRange_coe

/-- Submodule form of density. -/
theorem osEmbed_range_topologicalClosure :
    (LinearMap.range (osEmbed B)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  exact osEmbed_denseRange B

/-- The kernel of the embedding is exactly the null space. -/
theorem osEmbed_eq_zero_iff {f : A} : osEmbed B f = 0 ↔ B.form f f = 0 := by
  rw [B.form_self_eq_zero_iff_re, ← osEmbed_norm_sq]
  constructor
  · intro h; rw [h]; simp
  · intro h; exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

theorem osEmbed_ker : LinearMap.ker (osEmbed B) = osNullSpace B := by
  ext f
  rw [LinearMap.mem_ker, osEmbed_eq_zero_iff, mem_osNullSpace]

/-- Two continuous linear maps out of the OS Hilbert space that agree on the
image of `A` are equal. -/
theorem osHilbert_clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : OSHilbert B →L[ℂ] F} (h : ∀ f, S (osEmbed B f) = T (osEmbed B f)) : S = T :=
  ContinuousLinearMap.coeFn_injective
    ((osEmbed_denseRange B).equalizer S.continuous T.continuous (funext h))

/-- A vector orthogonal to the image of `A` is zero. -/
theorem eq_zero_of_forall_inner_osEmbed {v : OSHilbert B}
    (h : ∀ f, ⟪osEmbed B f, v⟫_ℂ = 0) : v = 0 := by
  have hall : ∀ w : OSHilbert B, ⟪w, v⟫_ℂ = 0 := fun w =>
    (osEmbed_denseRange B).induction_on w
      (isClosed_eq (by fun_prop) continuous_const) h
  exact inner_self_eq_zero.mp (hall v)

/-! ## A concrete source: reflection-positive kernels on finitely supported functions -/

/-- A reflection-positive Schwinger kernel on a set `X` of positive-time
configurations (points, tuples of points, Wilson loops, …): `K x y` is the
Schwinger function of the reflected configuration `Θx` together with `y`.
Reflection positivity is the statement that `K` is Hermitian positive
semi-definite on finitely supported coefficient functions. -/
structure SchwingerPosData (X : Type*) where
  /-- The reflected two-configuration Schwinger function. -/
  K : X → X → ℂ
  /-- Hermitian symmetry. -/
  herm : ∀ x y, starRingEnd ℂ (K x y) = K y x
  /-- Reflection positivity on finitely supported coefficient functions. -/
  psd : ∀ c : X →₀ ℂ,
    0 ≤ (c.sum fun x a => c.sum fun y b => starRingEnd ℂ a * K x y * b).re

namespace SchwingerPosData

variable {X : Type*} (S : SchwingerPosData X)

/-- The sesquilinear form `⟨c, d⟩ = ∑ₓ ∑ᵧ conj(cₓ) K(x, y) dᵧ`. -/
noncomputable def formFun (c d : X →₀ ℂ) : ℂ :=
  c.sum fun x a => d.sum fun y b => starRingEnd ℂ a * S.K x y * b

/-- **A reflection-positive kernel yields an OS form** on `X →₀ ℂ`. -/
noncomputable def toForm : OSSesquilinearForm (X →₀ ℂ) where
  form := S.formFun
  map_add_left c c' d := by
    unfold formFun
    rw [Finsupp.sum_add_index']
    · intro x
      simp
    · intro x a a'
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun y _ => ?_
      rw [map_add]
      ring
  map_smul_left r c d := by
    unfold formFun
    rw [Finsupp.sum_smul_index' (by intro x; simp), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [smul_eq_mul, map_mul]
    ring
  map_add_right c d d' := by
    unfold formFun
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Finsupp.sum_add_index']
    · intro y
      simp
    · intro y b b'
      ring
  map_smul_right r c d := by
    unfold formFun
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Finsupp.sum_smul_index' (by intro y; simp), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [smul_eq_mul]
    ring
  conj_symm c d := by
    unfold formFun
    simp only [Finsupp.sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_mul, Complex.conj_conj, S.herm]
    ring
  pos_re c := S.psd c

@[simp] theorem toForm_form (c d : X →₀ ℂ) :
    S.toForm.form c d = c.sum fun x a => d.sum fun y b => starRingEnd ℂ a * S.K x y * b :=
  rfl

/-- On point configurations the form is the kernel. -/
theorem toForm_single (x y : X) (a b : ℂ) :
    S.toForm.form (Finsupp.single x a) (Finsupp.single y b)
      = starRingEnd ℂ a * S.K x y * b := by
  rw [toForm_form, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- The OS Hilbert space of a reflection-positive Schwinger kernel. -/
abbrev Hilbert : Type _ := OSHilbert S.toForm

/-- The vector of the OS Hilbert space attached to a configuration `x`. -/
noncomputable def vec (x : X) : S.Hilbert := osEmbed S.toForm (Finsupp.single x 1)

/-- **The reconstructed inner product reproduces the Schwinger kernel.** -/
theorem inner_vec (x y : X) : ⟪S.vec x, S.vec y⟫_ℂ = S.K x y := by
  rw [vec, vec, osEmbed_inner, toForm_single]
  simp

/-- The configuration vectors span a dense subspace. -/
theorem dense_span_vec :
    Dense ((Submodule.span ℂ (Set.range S.vec) : Submodule ℂ S.Hilbert) : Set S.Hilbert) := by
  refine Dense.mono ?_ (osEmbed_denseRange S.toForm)
  rintro _ ⟨c, rfl⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      rw [map_add]
      exact Submodule.add_mem _ hc hd
  | single x a =>
      have h : osEmbed S.toForm (Finsupp.single x a) = a • S.vec x := by
        rw [vec, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end SchwingerPosData

end YangMills.OS
