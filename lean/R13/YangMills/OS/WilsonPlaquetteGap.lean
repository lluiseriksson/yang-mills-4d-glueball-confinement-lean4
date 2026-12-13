import YangMills.OS.WilsonField
import YangMills.OS.HankelTransfer
import YangMills.RG.ConcreteGaugeRGFidelity

/-!
# From Wilson clustering to a transfer gap in a cyclic plaquette sector

Take the time axis to be direction zero, with the canonical (0,1)-plaquette.
The separation is fixed *before* taking the volume limit. This avoids both
winding around a fixed torus and padding a finite sequence with zeros.

We obtain subsequential limits and exponential decay unconditionally in the
certified window. Reconstruction requires site reflection positivity of the
limiting connected two-point function, explicitly stated as finite Hankel
inequalities. No transfer, matrix-element identification, or totality
hypothesis is supplied by the caller.
-/

noncomputable section
namespace YangMills.OS

open MeasureTheory GaugeConfig RG Filter Topology
open scoped RealInnerProductSpace

variable {d k : ℕ} [NeZero d] [NeZero k] (hd : 2 ≤ d)

/-- Ordinary Wilson covariance on the torus of side n+1, in single lattice steps. -/
def axisCov (β : ℝ) (f : Color k → ℝ) (n t : ℕ) : ℝ :=
  truncatedPlaquetteCorrelatorOfMeasure
    (wilsonGibbsMeasure (d := d) (N := n + 1) k β) f
    (canonicalPlaquette d (n + 1) hd 0) (canonicalPlaquette d (n + 1) hd t)

theorem axisCov_even (β : ℝ) (f : Color k → ℝ) (n t : ℕ) :
    axisCov hd β f n (2 * t) = canonicalCorrelator hd
      (wilsonGibbsMeasure (d := d) (N := n + 1) k β) f t := rfl

/-- All times, including the variance, use the same increasing sequence of volumes. -/
def AxisLimit (β : ℝ) (f : Color k → ℝ) (c : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t,
    Tendsto (fun n => axisCov hd β f (φ n) t) atTop (𝓝 (c t))

theorem axisCov_bounded (β : ℝ) {f : Color k → ℝ} (hf : ∀ g, |f g| ≤ 1) (n t : ℕ) :
    |axisCov hd β f n t| ≤ 2 := by
  let μ := wilsonGibbsMeasure (d := d) (N := n + 1) k β
  have bound (g : GaugeConfig d (n + 1) (Color k) → ℝ) (hg : ∀ A, |g A| ≤ 1) :
      |∫ A, g A ∂μ| ≤ 1 := by
    have h : ∀ᵐ A ∂μ, ‖g A‖ ≤ 1 := Eventually.of_forall fun A => by
      simpa only [Real.norm_eq_abs] using hg A
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const h
  unfold axisCov truncatedPlaquetteCorrelatorOfMeasure
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, show (2 : ℝ) = 1 + 1 by norm_num]
  refine add_le_add (bound _ fun A => ?_) (mul_le_one₀ (bound _ fun _ => hf _)
    (abs_nonneg _) (bound _ fun _ => hf _))
  rw [abs_mul]
  exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)

/-- Sequential compactness delivers a common limit for every time, without
assuming uniqueness of the thermodynamic limit. -/
theorem exists_axisLimit (β : ℝ) {f : Color k → ℝ} (hf : ∀ g, |f g| ≤ 1) :
    ∃ c, AxisLimit hd β f c := by
  have hs : IsCompact (Set.univ.pi fun _ : ℕ => Set.Icc (-2 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨c, _, φ, hφ, hlim⟩ := hs.tendsto_subseq (x := axisCov hd β f)
    (fun n t _ => abs_le.mp (axisCov_bounded hd β hf n t))
  exact ⟨c, φ, hφ, tendsto_pi_nhds.mp hlim⟩

/-- Each fixed reflected test is nonnegative on sufficiently large tori.
The threshold can depend on the test. No periodic covariance is required
to be Hankel positive at all times. -/
def AxisPositive (β : ℝ) (f : Color k → ℝ) : Prop :=
  ∀ x : ℕ →₀ ℝ, ∀ᶠ n in atTop,
    0 ≤ x.sum fun i a => x.sum fun j b => a * b * axisCov hd β f n (i+j)

/-- Pass finite reflection inequalities through the same subsequence for
every entry of each quadratic form. -/
theorem AxisPositive.hankel {β : ℝ} {f : Color k → ℝ} {c : ℕ → ℝ}
    (hp : AxisPositive hd β f) (hl : AxisLimit hd β f c) : HankelPositive c := by
  obtain ⟨φ, hφ, hlim⟩ := hl
  intro x
  have ht : Tendsto (fun n => x.sum fun i a =>
      x.sum fun j b => a * b * axisCov hd β f (φ n) (i+j)) atTop
      (𝓝 (x.sum fun i a => x.sum fun j b => a * b * c (i+j))) := by
    unfold Finsupp.sum
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (hlim (i+j)).const_mul _
  exact ge_of_tendsto ht (hφ.tendsto_atTop.eventually (hp x))

/-- The window and the decay constant are independent of the chosen subsequence. -/
theorem sun_axis_clustering (k : ℕ) [NeZero k] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| ≤ β₀ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Color k → ℝ, Measurable f → (∀ g, |f g| ≤ 1) →
      ∀ c, AxisLimit hd β f c → ∀ t, |c t| ≤ C * Real.exp (-(1/2)) ^ t := by
  obtain ⟨β₀, hpos, hw⟩ := sun_lattice_exponential_clustering_uniform (d := d) k
  refine ⟨β₀, hpos, fun β hβ => ?_⟩
  obtain ⟨C, hC, hb⟩ := hw β hβ
  refine ⟨max 2 C, hC.trans (le_max_right _ _), fun f hm hf c hlim t => ?_⟩
  obtain ⟨φ, hφ, ht⟩ := hlim
  apply le_of_tendsto (ht t).abs
  filter_upwards [eventually_ge_atTop (2 * t)] with n hn
  by_cases ht0 : t = 0
  · subst t
    rw [pow_zero, mul_one]
    exact (axisCov_bounded hd β hf _ _).trans (le_max_left _ _)
  have hsize : 2 * t ≤ φ n + 1 := hn.trans ((hφ.id_le n).trans (Nat.le_succ _))
  have hne := canonicalPlaquette_ne (N := φ n + 1) (τ := t) hd
    (by rw [Nat.mod_eq_of_lt (by omega)]; exact ht0)
  have he := hb (φ n + 1) f hm hf _ _ hne
  rw [canonicalPlaquette_dist_eq hd hsize] at he
  rw [axisCov, truncatedPlaquetteCorrelatorOfMeasure_wilsonGibbs, ← Real.exp_nat_mul,
    show (t : ℝ) * -(1/2) = -(1/2 * (t : ℝ)) by ring]
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- The OS operator is constructed on the completion of the reflected translates
and the vacuum. Its square is positive and has rate exp(-1) per two lattice steps. -/
theorem sun_plaquette_transfer_gap (k : ℕ) [NeZero k] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| ≤ β₀ →
      ∀ f : Color k → ℝ, Measurable f → (∀ g, |f g| ≤ 1) →
      ∀ D : Hankel.Data, AxisLimit hd β f D.cov →
      ∃ T : Hankel.Space D →L[ℝ] Hankel.Space D,
        VacuumTransfer T (Hankel.vacuum D) ∧
        ‖projectedTransfer T (Hankel.vacuum D)‖ ≤ Real.exp (-(1/2)) ∧
        Hankel.RestrictedGap D T (Real.exp (-(1/2))) ∧
        Real.exp (-(1/2)) < 1 ∧
        (∀ n, connCorr T (Hankel.vacuum D) (Hankel.state D) n = D.cov n) ∧
        VacuumTransfer (T ^ 2) (Hankel.vacuum D) ∧ (T ^ 2).IsPositive ∧
        ‖projectedTransfer (T ^ 2) (Hankel.vacuum D)‖ ≤ Real.exp (-1) := by
  obtain ⟨β₀, hpos, hw⟩ := sun_axis_clustering hd k
  refine ⟨β₀, hpos, fun β hβ f hm hf D hlim => ?_⟩
  obtain ⟨C, hC, hc⟩ := hw β hβ
  obtain ⟨T, hT, hg, hrest, _, hid⟩ := Hankel.transfer_gap D (Real.exp_pos _) hC
    (hc f hm hf D.cov hlim)
  refine ⟨T, hT, hg, hrest, Real.exp_lt_one_iff.mpr (by norm_num), hid, ?_⟩
  have hs := Hankel.square_gap hT hg
  rw [← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * -(1/2) = -1 by norm_num] at hs
  exact hs


/-- Finite-volume criterion. Both inputs are inequalities on the actual Gibbs
integrals. A variance lower bound keeps the sector nonzero in the limit.
The conclusion identifies all matrix elements along one common subsequence. -/
theorem sun_transfer_gap_of_axisPositive (k : ℕ) [NeZero k] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| ≤ β₀ →
      ∀ f : Color k → ℝ, Measurable f → (∀ g, |f g| ≤ 1) → AxisPositive hd β f →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ axisCov hd β f n 0) →
      ∃ (D : Hankel.Data) (T : Hankel.Space D →L[ℝ] Hankel.Space D),
        VacuumTransfer T (Hankel.vacuum D) ∧
        ⟪Hankel.vacuum D, Hankel.state D⟫ = 0 ∧ Hankel.state D ≠ 0 ∧
        ‖projectedTransfer T (Hankel.vacuum D)‖ ≤ Real.exp (-(1/2)) ∧
        Hankel.RestrictedGap D T (Real.exp (-(1/2))) ∧
        Real.exp (-(1/2)) < 1 ∧
        (T ^ 2).IsPositive ∧ ‖projectedTransfer (T ^ 2) (Hankel.vacuum D)‖ ≤ Real.exp (-1) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t,
          Tendsto (fun n => axisCov hd β f (φ n) t) atTop
            (𝓝 (connCorr T (Hankel.vacuum D) (Hankel.state D) t)) := by
  obtain ⟨β₀, hpos, hw⟩ := sun_plaquette_transfer_gap hd k
  refine ⟨β₀, hpos, fun β hβ f hm hf hp hv => ?_⟩
  obtain ⟨c, hl⟩ := exists_axisLimit hd β hf
  let D : Hankel.Data := ⟨c, AxisPositive.hankel hd hp hl⟩
  obtain ⟨T, hT, hg, hrest, hr, hid, _, hp2, hg2⟩ := hw β hβ f hm hf D hl
  obtain ⟨φ, hφ, hlim⟩ := hl
  refine ⟨D, T, hT, ?_, ?_, hg, hrest, hr, hp2, hg2, φ, hφ, fun t => ?_⟩
  · change ⟪(1 : ℝ), (0 : ℝ)⟫ + ⟪(0 : Hankel.Sector D), Hankel.source D⟫ = 0
    simp
  · obtain ⟨δ, hδ, hv⟩ := hv
    have hc : 0 < connCorr T (Hankel.vacuum D) (Hankel.state D) 0 := by
      rw [hid]
      exact hδ.trans_le (ge_of_tendsto (hlim 0) (hφ.tendsto_atTop.eventually hv))
    intro hz
    simp [hz, connCorr] at hc
  · rw [hid]
    exact hlim t

end YangMills.OS
