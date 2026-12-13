import YangMills.OS.TransferGap

/-!
# Reconstruction from a connected two-point function

For a centered observable with real autocorrelation c, reflection across time zero
gives the Hankel form c(i+j) on its forward translates. Positivity of this form is
the two-point reflection positivity needed here. Completion of a seminormed space
identifies its null vectors. The bound below is proved *before* completion, so it
also proves that translation respects the null space.

Only the cyclic sector of the observable is reconstructed. No assumption about
density of single-plaquette observables in a larger theory is needed.
-/

noncomputable section
namespace YangMills.OS

open scoped RealInnerProductSpace
open UniformSpace

/-- Site reflection positivity on finite linear combinations of time translates. -/
def HankelPositive (c : ℕ → ℝ) : Prop :=
  ∀ x : ℕ →₀ ℝ, 0 ≤ x.sum fun i a => x.sum fun j b => a * b * c (i + j)

namespace Hankel

/-- The covariance and its positive reflected form determine the Hilbert space. -/
structure Data where
  cov : ℕ → ℝ
  rp : HankelPositive cov

@[nolint unusedArguments]
abbrev Test (_D : Data) := ℕ →₀ ℝ

variable (D : Data)

instance : PreInnerProductSpace.Core ℝ (Test D) where
  inner x y := x.sum fun i a => y.sum fun j b => a * b * D.cov (i + j)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    rw [Finsupp.sum_comm]
    congr! 6
    ring_nf
  add_left _ _ _ := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left _ _ _ := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]
  re_inner_nonneg := D.rp

instance : SeminormedAddCommGroup (Test D) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (Test D) := .ofCore _

/-- Vacuum-orthogonal Hilbert space, with null vectors quotiented by completion. -/
abbrev Sector := Completion (Test D)

/-- Forward translation on test vectors. -/
def advance (n : ℕ) : Test D →ₗ[ℝ] Test D := Finsupp.lmapDomain ℝ ℝ (· + n)

theorem advance_single (i n : ℕ) (a : ℝ) :
    advance D n (Finsupp.single i a) = Finsupp.single (i + n) a :=
  Finsupp.mapDomain_single

theorem inner_single (i j : ℕ) (a b : ℝ) :
    @inner ℝ (Test D) _ (Finsupp.single i a) (Finsupp.single j b) =
      a * b * D.cov (i + j) := by
  change (Finsupp.single i a).sum (fun k u =>
    (Finsupp.single j b).sum fun l v => u * v * D.cov (k + l)) = _
  simp

theorem advance_symm (n : ℕ) (x y : Test D) :
    ⟪advance D n x, y⟫ = ⟪x, advance D n y⟫ := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a x _ _ ih =>
    rw [map_add, inner_add_left, inner_add_left, ih]
    congr 1
    clear ih
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j b y _ _ ih =>
      rw [map_add, inner_add_right, inner_add_right, ih, advance_single, advance_single,
        inner_single, inner_single, show i + n + j = i + (j + n) by omega]

theorem advance_add (n m : ℕ) (x : Test D) :
    advance D m (advance D n x) = advance D (n + m) x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a x _ _ ih => rw [map_add, map_add, map_add, ih, advance_single,
      advance_single, advance_single, add_assoc]

variable {r C : ℝ}

/-- The constants for finite combinations may depend on the test vector. -/
theorem advance_decay (hr : 0 < r) (hC : 0 ≤ C)
    (hc : ∀ n, |D.cov n| ≤ C * r ^ n) (x : Test D) :
    ∃ B : ℝ, ∀ n : ℕ, ‖advance D n x‖ ≤ B * r ^ n := by
  induction x using Finsupp.induction with
  | zero => exact ⟨0, by simp⟩
  | single_add i a x _ _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨|a| * Real.sqrt C * r ^ i + B, fun n => ?_⟩
    rw [map_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB n))
    rw [advance_single]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, inner_single]
    calc
      _ ≤ a * a * (C * r ^ (i + n + (i + n))) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc _)) (mul_self_nonneg _)
      _ = _ := by
        rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hC]
        ring

/-- Removing the prefactor by Cauchy-Schwarz. For the bounded sequence
u(n) = ‖Sⁿ x‖ / rⁿ we have u(n)² ≤ ‖x‖ u(2n), hence sup u ≤ ‖x‖. -/
theorem advance_bound (hr : 0 < r) (hC : 0 ≤ C)
    (hc : ∀ n, |D.cov n| ≤ C * r ^ n) (x : Test D) :
    ‖advance D 1 x‖ ≤ r * ‖x‖ := by
  let u (n : ℕ) := ‖advance D n x‖ / r ^ n
  obtain ⟨B, hB⟩ := advance_decay D hr hC hc x
  have hb : BddAbove (Set.range u) :=
    ⟨B, by rintro _ ⟨n, rfl⟩; exact (div_le_iff₀ (pow_pos hr n)).mpr (hB n)⟩
  have hu (n : ℕ) : 0 ≤ u n := div_nonneg (norm_nonneg _) (pow_pos hr _).le
  have hs : (⨆ n, u n) ≤ Real.sqrt (‖x‖ * (⨆ n, u n)) := by
    apply ciSup_le
    intro n
    apply Real.le_sqrt_of_sq_le
    calc
      u n ^ 2 = ⟪x, advance D (n + n) x⟫ / r ^ (n + n) := by
        rw [← advance_add, ← advance_symm, real_inner_self_eq_norm_sq, pow_add, ← sq, div_pow]
      _ ≤ ‖x‖ * u (n + n) := by
        rw [show ‖x‖ * u (n + n) = _ from (mul_div_assoc _ _ _).symm]
        exact div_le_div_of_nonneg_right (real_inner_le_norm _ _) (pow_pos hr _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_ciSup hb _) (norm_nonneg _)
  have hn := (hu 1).trans (le_ciSup hb 1)
  have hs' := (Real.le_sqrt hn (mul_nonneg (norm_nonneg x) hn)).mp hs
  have h : u 1 ≤ ‖x‖ := (le_ciSup hb 1).trans (by nlinarith [norm_nonneg x])
  simpa [mul_comm] using (div_le_iff₀ (pow_pos hr 1)).mp h

/-- The state created by the centered observable at time zero. -/
def source : Sector D := ((Finsupp.single 0 1 : Test D) : Completion (Test D))

/-- The reconstructed one-step transfer on the completed fluctuation space. -/
theorem reconstruct (hr : 0 < r) (hC : 0 ≤ C) (hc : ∀ n, |D.cov n| ≤ C * r ^ n) :
    ∃ S : Sector D →L[ℝ] Sector D, ‖S‖ ≤ r ∧
      (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧
      (∀ x : Test D, S x = (advance D 1 x : Sector D)) ∧
      ∀ n : ℕ, ⟪source D, (S ^ n) (source D)⟫ = D.cov n := by
  let S := ((advance D 1).mkContinuous r (advance_bound D hr hC hc)).completion
  have hS (x : Test D) : S x = (advance D 1 x : Sector D) :=
    ContinuousLinearMap.completion_apply_coe _ _
  refine ⟨S, ?_, ?_, hS, ?_⟩
  · apply S.opNorm_le_bound hr.le
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x =>
      rw [hS, Completion.norm_coe, Completion.norm_coe]
      exact advance_bound D hr hC hc x
  · intro x y
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x y =>
      rw [hS, hS, Completion.inner_coe, Completion.inner_coe]
      exact advance_symm D 1 x y
  · intro n
    have hpow : (S ^ n) (source D) = ((Finsupp.single n 1 : Test D) : Sector D) := by
      induction n with
      | zero => rw [pow_zero, ContinuousLinearMap.one_apply]; rfl
      | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hS, advance_single]
    rw [hpow, source, Completion.inner_coe (E := Test D), inner_single D]
    simp

/-- Adjoin the unit state to the centered OS sector. -/
abbrev Space := WithLp 2 (ℝ × Sector D)

def vacuum : Space D := WithLp.toLp 2 (1, 0)
def state : Space D := WithLp.toLp 2 (0, source D)

/-- On the vacuum line translation is the identity. -/
def adjoinVacuum (S : Sector D →L[ℝ] Sector D) : Space D →L[ℝ] Space D :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Sector D)
  e.symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.id ℝ ℝ).prodMap S).comp e.toContinuousLinearMap)

/-- Embed the completed centered space in the full OS space. -/
def embed (x : Sector D) : Space D := WithLp.toLp 2 (0, x)

theorem norm_embed (x : Sector D) : ‖embed D x‖ = ‖x‖ :=
  WithLp.norm_toLp_snd 2 ℝ (Sector D) x

theorem mem_range_embed (v : Space D) :
    v ∈ Set.range (embed D) ↔ ⟪vacuum D, v⟫ = 0 := by
  change _ ↔ ⟪(1 : ℝ), v.fst⟫ + ⟪(0 : Sector D), v.snd⟫ = 0
  rw [inner_zero_left, add_zero, show ⟪(1 : ℝ), v.fst⟫ = v.fst from mul_one _]
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    refine ⟨v.snd, ?_⟩
    unfold embed
    rw [← h]
    rfl

/-- The restriction acts on the completed centered space. The intertwining
identity specifies the restriction on every vector in the vacuum complement. -/
def RestrictedGap (T : Space D →L[ℝ] Space D) (r : ℝ) : Prop :=
  ∃ R : Sector D →L[ℝ] Sector D, (∀ x, T (embed D x) = embed D (R x)) ∧
    ‖R‖ ≤ r ∧ ∀ a ∈ spectrum ℝ R, |a| ≤ r

theorem spectrum_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : E →L[ℝ] E} (hs : ‖S‖ ≤ r) :
    ∀ a ∈ spectrum ℝ S, |a| ≤ r := by
  intro a ha
  have hi : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [← Real.norm_eq_abs]
  exact (spectrum.norm_le_norm_mul_of_mem ha).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hi).trans hs)

theorem restricted_gap {S : Sector D →L[ℝ] Sector D} (hs : ‖S‖ ≤ r) :
    RestrictedGap D (adjoinVacuum D S) r :=
  ⟨S, fun _ => rfl, hs, spectrum_bound hs⟩

/-- Full transfer statement in the real OS API. The time-zero identity includes
the variance, so a positive variance certifies a nontrivial fluctuation space. -/
theorem transfer_gap (hr : 0 < r) (hC : 0 ≤ C) (hc : ∀ n, |D.cov n| ≤ C * r ^ n) :
    ∃ T : Space D →L[ℝ] Space D, VacuumTransfer T (vacuum D) ∧
      ‖projectedTransfer T (vacuum D)‖ ≤ r ∧ RestrictedGap D T r ∧
      (∀ x : Test D, T (WithLp.toLp 2 (0, (x : Sector D))) =
        WithLp.toLp 2 (0, (advance D 1 x : Sector D))) ∧
      ∀ n, connCorr T (vacuum D) (state D) n = D.cov n := by
  obtain ⟨S, hnorm, hsym, hstep, hcorr⟩ := reconstruct D hr hC hc
  let T := adjoinVacuum D S
  have act (x : Space D) : T x = WithLp.toLp 2 (x.fst, S x.snd) := rfl
  have vac (x : Space D) : ⟪vacuum D, x⟫ = x.fst := by
    change ⟪(1 : ℝ), x.fst⟫ + ⟪(0 : Sector D), x.snd⟫ = _
    rw [inner_zero_left, add_zero]
    exact mul_one _
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, restricted_gap D hnorm, ?_, ?_⟩
  · intro x y
    change ⟪x.fst, y.fst⟫ + ⟪S x.snd, y.snd⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, S y.snd⟫
    rw [hsym]
  · rw [vacuum, WithLp.norm_toLp_fst, norm_one]
  · change WithLp.toLp 2 ((1 : ℝ), S 0) = _
    rw [map_zero]; rfl
  · apply ContinuousLinearMap.opNorm_le_bound _ hr.le
    intro x
    have eq : projectedTransfer T (vacuum D) x = WithLp.toLp 2 (0, S x.snd) := by
      rw [projectedTransfer_apply, act, vac, vacuum]
      change WithLp.toLp 2 (x.fst - x.fst • (1 : ℝ), S x.snd - x.fst • (0 : Sector D)) = _
      simp
    rw [eq, WithLp.norm_toLp_snd]
    exact (S.le_opNorm _).trans (mul_le_mul hnorm (WithLp.norm_snd_le ℝ x)
      (norm_nonneg _) hr.le)
  · intro x
    change WithLp.toLp 2 ((0 : ℝ), S x) = _
    rw [hstep]
  · intro n
    have hpow : (T ^ n) (state D) = WithLp.toLp 2 (0, (S ^ n) (source D)) := by
      induction n with
      | zero => rw [pow_zero, pow_zero, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply]
                rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ih]
        rfl
    rw [connCorr, hpow, vac]
    change ⟪(0 : ℝ), (0 : ℝ)⟫ + ⟪source D, (S ^ n) (source D)⟫ - (0 : ℝ) ^ 2 = _
    rw [hcorr]
    simp

/-- Site reflection gives a symmetric transfer. Its two-step translation is
positive, even without separately assuming link reflection positivity. -/
theorem square_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (hT : VacuumTransfer T Ω)
    (hg : ‖projectedTransfer T Ω‖ ≤ r) :
    VacuumTransfer (T ^ 2) Ω ∧ (T ^ 2).IsPositive ∧
      ‖projectedTransfer (T ^ 2) Ω‖ ≤ r ^ 2 := by
  refine ⟨⟨hT.pow_symm 2, hT.unit, hT.pow_fix 2⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    exact hT.pow_symm 2 x y
  · intro x
    change 0 ≤ ⟪T (T x), x⟫
    rw [hT.symm]
    exact real_inner_self_nonneg
  · have eq : projectedTransfer (T ^ 2) Ω = projectedTransfer T Ω ^ 2 := by
      ext x
      exact (hT.projected_pow_succ x 1).symm
    rw [eq]
    rw [sq, sq]
    exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) hg)

end Hankel
end YangMills.OS
