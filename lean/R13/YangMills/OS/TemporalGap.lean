import YangMills.OS.WilsonSquareSpectrum

/-!
# From reflected temporal clustering to a real Hilbert space gap

Only the rate must be common. Each member of a total family can have
its own prefactor and onset time. Even separations suffice. The proof
removes the prefactor on individual orbits before taking the closure.
-/

noncomputable section
namespace YangMills.OS
open Filter
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H} {r : ℝ}

/-- The real analogue of the complex orbit submodule. -/
def realDecay (S : H →L[ℝ] H) (r : ℝ) : Submodule ℝ H where
  carrier := {v | ∃ C : ℝ, ∀ n : ℕ, ‖(S ^ n) v‖ ≤ C * r ^ n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A+B,fun n => ?_⟩
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA n) (hB n))
  smul_mem' := by
    rintro c v ⟨A,hA⟩
    refine ⟨‖c‖*A,fun n => ?_⟩
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA n) (norm_nonneg _)

/-- Cauchy-Schwarz gives u(n)² ≤ ‖v‖ u(2n) for the scaled norms.
Taking their finite supremum eliminates the orbit-dependent constant. -/
theorem realDecay.bound {S : H →L[ℝ] H} (hs : ∀ v w, ⟪S v,w⟫ = ⟪v,S w⟫)
    (hr : 0 < r) {v : H} (hv : v ∈ realDecay S r) : ‖S v‖ ≤ r * ‖v‖ := by
  let u (n : ℕ) := ‖(S ^ n) v‖ / r ^ n
  obtain ⟨C,hC⟩ := hv
  have hb : BddAbove (Set.range u) :=
    ⟨C, by rintro _ ⟨n,rfl⟩; exact (div_le_iff₀ (pow_pos hr n)).mpr (hC n)⟩
  have hn : 0 ≤ ⨆ n, u n :=
    (div_nonneg (norm_nonneg _) (pow_pos hr 1).le).trans (le_ciSup hb 1)
  have he : (⨆ n, u n) ≤ Real.sqrt (‖v‖ * (⨆ n, u n)) := by
    apply ciSup_le
    intro n
    apply Real.le_sqrt_of_sq_le
    calc
      u n ^ 2 = ⟪v,(S ^ (2*n)) v⟫ / r ^ (2*n) := by
        rw [inner_pow_two_mul hs, mul_comm 2 n, pow_mul, div_pow]
      _ ≤ ‖v‖ * u (2*n) := by
        unfold u
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (real_inner_le_norm _ _) (pow_pos hr _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_ciSup hb _) (norm_nonneg _)
  have hsq := (Real.le_sqrt hn (mul_nonneg (norm_nonneg v) hn)).mp he
  have h : u 1 ≤ ‖v‖ := (le_ciSup hb 1).trans (by nlinarith [norm_nonneg v])
  simpa [mul_comm] using (div_le_iff₀ (pow_pos hr 1)).mp h

/-- At separation 2n the connected correlator is the squared norm
of the projected orbit at n. The finitely many early terms are harmless. -/
theorem VacuumTransfer.mem_realDecay (ht : VacuumTransfer T Ω) (hr : 0 < r) {v : H}
    {C : ℝ} (hc : ∀ᶠ n : ℕ in atTop, |connCorr T Ω v (2*n)| ≤ C * r ^ (2*n)) :
    v ∈ realDecay (projectedTransfer T Ω) r := by
  let S := projectedTransfer T Ω
  let u (n : ℕ) := ‖(S ^ n) v‖ / r ^ n
  have h : ∀ᶠ n in atTop, u n ≤ Real.sqrt C := by
    filter_upwards [hc,eventually_gt_atTop 0] with n hn hn0
    apply Real.le_sqrt_of_sq_le
    have hi : 2*n = (2*n-1)+1 := by omega
    rw [hi,ht.connCorr_eq,← hi,inner_pow_two_mul ht.projected_symm] at hn
    unfold u S
    rw [div_pow, ← pow_mul, mul_comm n 2, div_le_iff₀ (pow_pos hr _)]
    exact le_of_abs_le hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨B,hB⟩ := ((Set.toFinite (Set.Iio N)).image u).bddAbove
  refine ⟨max B (Real.sqrt C),fun n => (div_le_iff₀ (pow_pos hr _)).mp ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB (Set.mem_image_of_mem u hn)).trans (le_max_left _ _)
  · exact (hN n hn).trans (le_max_right _ _)

theorem VacuumTransfer.gap_of_total_even (ht : VacuumTransfer T Ω) (hr : 0 < r)
    {A : Type*} (v : A → H) (hd : Dense (Submodule.span ℝ (Set.range v) : Set H))
    (hc : ∀ a, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |connCorr T Ω (v a) (2*n)| ≤ C * r ^ (2*n)) :
    ‖projectedTransfer T Ω‖ ≤ r := by
  have h : Submodule.span ℝ (Set.range v) ≤ realDecay (projectedTransfer T Ω) r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨_,ha⟩ := hc a
    exact ht.mem_realDecay hr ha
  apply ContinuousLinearMap.opNorm_le_bound _ hr.le
  intro x
  have hclosed : IsClosed {y | ‖projectedTransfer T Ω y‖ ≤ r * ‖y‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact hclosed.closure_subset_iff.mpr (fun _ hy => realDecay.bound ht.projected_symm hr (h hy))
    (hd x)

theorem VacuumTransfer.powers_le (ht : VacuumTransfer T Ω)
    (hg : ‖projectedTransfer T Ω‖ ≤ r) (n : ℕ) :
    ‖T ^ n - vacuumProjection Ω‖ ≤ r ^ n := by
  cases n with
  | succ n => exact WilsonSlab.Cube.remainder_bound ht hg n
  | zero =>
    rw [pow_zero,pow_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,vacuumProjection_apply,one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, ht.inner_vacuum_self,
      real_inner_self_eq_norm_sq, real_inner_comm v Ω]
    nlinarith [sq_nonneg ⟪Ω,v⟫]

variable [CompleteSpace H]

/-- Consequences of a rate for a normalized positive transfer. -/
structure TransferGap (T : H →L[ℝ] H) (Ω : H) (q : ℝ) : Prop where
  vacuum : VacuumTransfer T Ω
  selfAdjoint : T.adjoint = T
  positive : T.IsPositive
  bound : ‖projectedTransfer T Ω‖ ≤ q
  rate_lt : q < 1
  powers : ∀ n : ℕ, ‖T ^ n - vacuumProjection Ω‖ ≤ q ^ n
  spectrum : 1 ∈ spectrum ℝ T ∧ ∀ a ∈ spectrum ℝ T, a = 1 ∨ a ∈ Set.Icc 0 q
  fixed : ∀ v, T v = v ↔ v = ⟪Ω,v⟫ • Ω

theorem VacuumTransfer.gap (ht : VacuumTransfer T Ω) (hp : T.IsPositive)
    (hg : ‖projectedTransfer T Ω‖ ≤ r) (hr : r < 1) : TransferGap T Ω r :=
  ⟨ht,ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ht.symm,hp,hg,hr,
    ht.powers_le hg, ht.spectrum_gap hp hg, ht.fixed_line (hg.trans_lt hr)⟩

/-- A common mass gives the same one-step rate on every volume. The
identification of the reflected covariance is separate from its estimate.
The index type, test family and Hilbert space can all vary with volume. -/
theorem uniform_gap_of_reflected_decay {I : Type*} {Hs : I → Type} {A : I → Type*}
    [∀ i, NormedAddCommGroup (Hs i)] [∀ i, InnerProductSpace ℝ (Hs i)]
    [∀ i, CompleteSpace (Hs i)]
    {S : ∀ i, Hs i →L[ℝ] Hs i} {ω : ∀ i, Hs i}
    (ht : ∀ i, VacuumTransfer (S i) (ω i)) (hp : ∀ i, (S i).IsPositive)
    (v : ∀ i, A i → Hs i)
    (hd : ∀ i, Dense (Submodule.span ℝ (Set.range (v i)) : Set (Hs i)))
    (cov : ∀ i, A i → ℕ → ℝ)
    (hid : ∀ i a t, cov i a t = connCorr (S i) (ω i) (v i a) t)
    {m : ℝ} (hm : 0 < m)
    (hc : ∀ i a, ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, |cov i a t| ≤ C * Real.exp (-m * t)) :
    ∀ i, TransferGap (S i) (ω i) (Real.exp (-m)) := by
  intro i
  refine (ht i).gap (hp i) ((ht i).gap_of_total_even (Real.exp_pos _) (v i) (hd i) ?_)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hm))
  intro a
  obtain ⟨C,hC⟩ := hc i a
  refine ⟨C,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← hid, ← Real.exp_nat_mul, mul_comm _ (-m)]
  exact hN _ (by omega)

end YangMills.OS
