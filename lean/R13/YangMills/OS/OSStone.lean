/-
Released under the GNU Affero General Public License v3.0
as described in the file LICENSE.
-/

import YangMills.OS.OSTimeEvolution

/-!
# Layer 5. The common generator of Euclidean and real time

For any `D : OSData A`, the negative right derivative of the transfer semigroup
defines a densely defined self-adjoint operator on the OS completion. The
strong derivative of the real-time group at zero exists exactly on that
domain and equals `-i H`. The proof uses the holomorphic semigroup at strictly
positive real parts, so it requires neither a bounded Hamiltonian nor a
spectral gap. The massive two-level example attains the gap on this domain.

This concerns abstract time translations. It supplies no local fields,
spacetime covariance, Yang–Mills measure or continuum limit. M4/M5/Clay
remain OPEN.
-/

namespace YangMills.OS

open scoped InnerProductSpace
open Filter Topology

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A] (D : OSData A)

/-! ## Differentiation after positive Euclidean time -/

/-- The complex derivative applied to a fixed vector. -/
theorem osHolomorphicSemigroup_hasDerivAt_apply (v : OSHilbert D.B) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w => osHolomorphicSemigroup D w v)
      (deriv (osHolomorphicSemigroup D) z v) z := by
  have h := (osHolomorphicSemigroup_hasDerivAt D hz).differentiableAt.hasDerivAt
  simpa only [map_zero, add_zero] using h.clm_apply (hasDerivAt_const z v)

/-- Positive Euclidean time gives differentiability, including for vectors
outside the generator domain. -/
theorem osTransfer_hasDerivAt (v : OSHilbert D.B) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => osTransfer D t.toNNReal v)
      (deriv (osHolomorphicSemigroup D) (s : ℂ) v) s := by
  haveI := osHilbert_isScalarTower D.B
  have h := (osHolomorphicSemigroup_hasDerivAt_apply D v (z := s) hs).scomp s
    (hasDerivAt_id' s).ofReal_comp
  rw [Complex.ofReal_one, one_smul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  exact congrArg (fun L : OSHilbert D.B →L[ℂ] OSHilbert D.B => L v)
    (osHolomorphicSemigroup_eq_osTransfer D t ht).symm

/-- Differentiating a smoothed vector at zero amounts to differentiating
the original orbit at the smoothing time. -/
theorem osTransfer_hasDerivWithinAt_zero (v : OSHilbert D.B) {s : ℝ} (hs : 0 < s) :
    HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal (osTransfer D s.toNNReal v))
      (deriv (osHolomorphicSemigroup D) (s : ℂ) v) (Set.Ici 0) 0 := by
  have h := osTransfer_hasDerivAt D v hs
  have h' := HasDerivAt.comp_add_const 0 s (by simpa only [zero_add] using h :
    HasDerivAt (fun t : ℝ => osTransfer D t.toNNReal v)
      (deriv (osHolomorphicSemigroup D) (s : ℂ) v) (0 + s))
  have he (t : ℝ) (ht : 0 ≤ t) :
      osTransfer D t.toNNReal (osTransfer D s.toNNReal v) = osTransfer D (t + s).toNNReal v := by
    rw [Real.toNNReal_add ht hs.le, osTransfer_add_apply]
  exact h'.hasDerivWithinAt.congr he (he 0 le_rfl)

theorem osTransfer_mem_osHamDomain (v : OSHilbert D.B) {s : ℝ} (hs : 0 < s) :
    osTransfer D s.toNNReal v ∈ osHamDomain D := by
  refine ⟨-(deriv (osHolomorphicSemigroup D) (s : ℂ) v), ?_⟩
  rw [neg_neg]
  exact osTransfer_hasDerivWithinAt_zero D v hs

theorem osHam_osTransfer (v : OSHilbert D.B) {s : ℝ} (hs : 0 < s) :
    osHam D ⟨osTransfer D s.toNNReal v, osTransfer_mem_osHamDomain D v hs⟩ =
      -(deriv (osHolomorphicSemigroup D) (s : ℂ) v) := by
  apply osHam_eq_of_hasDerivWithinAt
  rw [neg_neg]
  exact osTransfer_hasDerivWithinAt_zero D v hs

/-- The domain contains the dense range of every positive-time transfer. -/
theorem osHamDomain_dense : Dense (osHamDomain D : Set (OSHilbert D.B)) := by
  refine Dense.mono ?_ (osTransfer_denseRange D (1 : ℝ).toNNReal)
  rintro _ ⟨v, rfl⟩
  exact osTransfer_mem_osHamDomain D v zero_lt_one

/-- The graph of the Hamiltonian can be tested entirely
inside the open half-plane. For the converse, extend the derivative to the
endpoint by strong continuity. -/
theorem osTransfer_hasDerivWithinAt_iff (v w : OSHilbert D.B) :
    HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal v) (-w) (Set.Ici 0) 0 ↔
      ∀ s : ℝ, 0 < s → deriv (osHolomorphicSemigroup D) (s : ℂ) v =
        -osTransfer D s.toNNReal w := by
  haveI := osHilbert_isScalarTower D.B
  constructor
  · intro h s hs
    have h' := ((osTransfer D s.toNNReal).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h
    change HasDerivWithinAt (fun t : ℝ => osTransfer D s.toNNReal (osTransfer D t.toNNReal v))
      (osTransfer D s.toNNReal (-w)) (Set.Ici 0) 0 at h'
    rw [map_neg] at h'
    have he (t : ℝ) : osTransfer D t.toNNReal (osTransfer D s.toNNReal v) =
        osTransfer D s.toNNReal (osTransfer D t.toNNReal v) := by
      rw [← osTransfer_add_apply, ← osTransfer_add_apply, add_comm]
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (osTransfer_hasDerivWithinAt_zero D v hs) (h'.congr (fun t _ => he t) (he 0))
  · intro h
    have hc (x : OSHilbert D.B) : Continuous (fun t : ℝ => osTransfer D t.toNNReal x) :=
      (osTransfer_strong_continuous D x).comp continuous_real_toNNReal
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
      (fun s hs => (osTransfer_hasDerivAt D v hs).differentiableAt.differentiableWithinAt)
      (hc v).continuousWithinAt self_mem_nhdsWithin ?_
    have ht := (hc w).neg.tendsto 0
    rw [Real.toNNReal_zero, osTransfer_zero, ContinuousLinearMap.one_apply] at ht
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((osTransfer_hasDerivAt D v hs).deriv.trans (h s hs)).symm

/-! ## Self-adjointness on the actual generator domain -/

/-- Differentiating the symmetry identity at a positive time preserves it. -/
theorem osTransfer_deriv_inner_symm (v y : OSHilbert D.B) {s : ℝ} (hs : 0 < s) :
    ⟪deriv (osHolomorphicSemigroup D) (s : ℂ) v, y⟫_ℂ =
      ⟪v, deriv (osHolomorphicSemigroup D) (s : ℂ) y⟫_ℂ := by
  have h₁ := (osTransfer_hasDerivAt D v hs).inner ℂ (hasDerivAt_const s y)
  have h₂ := (hasDerivAt_const s v).inner ℂ (osTransfer_hasDerivAt D y hs)
  simp only [inner_zero_left, inner_zero_right, zero_add, add_zero] at h₁ h₂
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun t => osTransfer_inner_symm D t.toNNReal v y))

/-- Testing the formal adjoint relation against `T(s)y` recovers the strong
right derivative, even when no clustering estimate is available. -/
theorem osHam_hasDerivWithinAt_of_adjoint (v w : OSHilbert D.B)
    (h : ∀ x : osHamDomain D, ⟪w, (x : OSHilbert D.B)⟫_ℂ = ⟪v, osHam D x⟫_ℂ) :
    HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal v) (-w) (Set.Ici 0) 0 := by
  refine (osTransfer_hasDerivWithinAt_iff D v w).mpr fun s hs => ext_inner_right ℂ fun y => ?_
  have h' := h ⟨osTransfer D s.toNNReal y, osTransfer_mem_osHamDomain D y hs⟩
  rw [osHam_osTransfer D y hs, inner_neg_right] at h'
  rw [osTransfer_deriv_inner_symm D v y hs, inner_neg_left, osTransfer_inner_symm, h', neg_neg]

/-- The Layer 3 Hamiltonian packaged as a partially defined linear operator. -/
noncomputable def osHamiltonian : OSHilbert D.B →ₗ.[ℂ] OSHilbert D.B :=
  ⟨osHamDomain D, osHam D⟩

/-- Equality with the Hilbert-space adjoint, including equality of domains. -/
theorem osHamiltonian_isSelfAdjoint : IsSelfAdjoint (osHamiltonian D) := by
  have hd : Dense ((osHamiltonian D).domain : Set (OSHilbert D.B)) := osHamDomain_dense D
  have hs : (osHamiltonian D).IsFormalAdjoint (osHamiltonian D) :=
    fun x y => (osHam_symm D x y).symm
  have ha := LinearPMap.adjoint_isFormalAdjoint hd
  rw [LinearPMap.isSelfAdjoint_def]
  refine LinearPMap.ext (le_antisymm ?_ (hs.le_adjoint hd).1) ?_
  · intro v hv
    exact ⟨_, osHam_hasDerivWithinAt_of_adjoint D v _ (ha ⟨v, hv⟩)⟩
  · intro v hv hv'
    exact LinearPMap.adjoint_apply_eq hd _ (hs ⟨v, hv'⟩)

/-- The graph is closed in the product Hilbert space. -/
theorem osHamiltonian_isClosed : (osHamiltonian D).IsClosed :=
  (osHamiltonian_isSelfAdjoint D).isClosed

/-! ## Wick rotation of the generator -/

/-- Exact factorization at positive Euclidean time, in either order. The
boundary limit is strong, with no assertion of norm continuity at zero. -/
theorem osWickRotation_factorization (v : OSHilbert D.B) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    osTransfer D s.toNNReal (osUnitaryGroup D t v) =
        osHolomorphicSemigroup D ((s : ℂ) + (t : ℂ) * Complex.I) v ∧
    osUnitaryGroup D t (osTransfer D s.toNNReal v) =
        osHolomorphicSemigroup D ((s : ℂ) + (t : ℂ) * Complex.I) v := by
  rw [← osHolomorphicSemigroup_eq_osTransfer D s hs]
  have hs' : 0 < (s : ℂ).re := hs
  have hc : ContinuousAt (fun ε : ℝ =>
      osHolomorphicSemigroup D ((s : ℂ) + ((ε : ℂ) + (t : ℂ) * Complex.I)) v) 0 := by
    refine ContinuousAt.clm_apply (ContinuousAt.comp (f := fun ε : ℝ =>
      (s : ℂ) + ((ε : ℂ) + (t : ℂ) * Complex.I)) (g := osHolomorphicSemigroup D) (x := 0)
      (osHolomorphicSemigroup_continuousAt D (by simpa using hs)) (by fun_prop)) continuousAt_const
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [Complex.ofReal_zero, zero_add] at hl
  constructor
  · have h := ((osHolomorphicSemigroup D (s : ℂ)).continuous.tendsto _).comp (osWickRotation D v t)
    refine tendsto_nhds_unique h (hl.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact osHolomorphicSemigroup_add_apply D hs' (by simpa using hε) v
  · refine tendsto_nhds_unique (osWickRotation D (osHolomorphicSemigroup D (s : ℂ) v) t)
      (hl.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [add_comm (s : ℂ)]
    exact osHolomorphicSemigroup_add_apply D (by simpa using hε) hs' v

/-- On a smoothed orbit the real-time tangent is `i` times the
complex derivative at the corresponding Euclidean time. -/
theorem osTransfer_osUnitaryGroup_hasDerivAt_zero (v : OSHilbert D.B) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => osTransfer D s.toNNReal (osUnitaryGroup D t v))
      (Complex.I • deriv (osHolomorphicSemigroup D) (s : ℂ) v) 0 := by
  haveI := osHilbert_isScalarTower D.B
  have hline : HasDerivAt (fun t : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add (s : ℂ)
  have h := (osHolomorphicSemigroup_hasDerivAt_apply D v (z := s) hs).scomp_of_eq
    (0 : ℝ) hline (by simp)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => (osWickRotation_factorization D v hs t).1)

/-- Differentiate a real-time orbit at any time using the group law. -/
theorem osUnitaryGroup_hasDerivAt_of_zero (v y : OSHilbert D.B)
    (h : HasDerivAt (fun r : ℝ => osUnitaryGroup D r v) y 0) (t : ℝ) :
    HasDerivAt (fun r : ℝ => osUnitaryGroup D r v) (osUnitaryGroup D t y) t := by
  haveI := osHilbert_isScalarTower D.B
  have h' := HasDerivAt.comp_sub_const t t (by simpa only [sub_self] using h :
    HasDerivAt (fun r : ℝ => osUnitaryGroup D r v) y (t - t))
  have hd := ((osUnitaryCLM D t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h'
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  change osUnitaryGroup D r v = osUnitaryGroup D t (osUnitaryGroup D (r - t) v)
  rw [← osUnitaryGroup_add, add_sub_cancel]

/-- Integrate the smoothed real-time derivative and cancel the injective
transfer operator *after* integration. No bounded inverse of `T(1)` is needed. -/
theorem osUnitaryGroup_integral (v : osHamDomain D) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, osUnitaryGroup D r (-Complex.I • osHam D v)) =
      osUnitaryGroup D t (v : OSHilbert D.B) - (v : OSHilbert D.B) := by
  let L := osTransfer D (1 : ℝ).toNNReal
  let x := (v : OSHilbert D.B)
  let y := -Complex.I • osHam D v
  have comm (r : ℝ) (a : OSHilbert D.B) : L (osUnitaryGroup D r a) = osUnitaryGroup D r (L a) := by
    obtain ⟨hl, hr⟩ := osWickRotation_factorization D a zero_lt_one r
    exact hl.trans hr.symm
  have h₀ : HasDerivAt (fun r : ℝ => osUnitaryGroup D r (L x)) (L y) 0 := by
    have h := osTransfer_osUnitaryGroup_hasDerivAt_zero D x zero_lt_one
    have he := (osTransfer_hasDerivWithinAt_iff D x (osHam D v)).mp
      (osHam_hasDerivWithinAt D v) 1 zero_lt_one
    rw [he, smul_neg, ← neg_smul] at h
    dsimp only [y]
    rw [map_smul]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => (comm r x).symm)
  have hd (r : ℝ) : HasDerivAt (fun u : ℝ => osUnitaryGroup D u (L x))
      (L (osUnitaryGroup D r y)) r := by
    rw [comm]
    exact osUnitaryGroup_hasDerivAt_of_zero D _ _ h₀ r
  have hc := osUnitaryGroup_strong_continuous D y
  apply osTransfer_injective D (1 : ℝ).toNNReal
  change L (∫ r in (0 : ℝ)..t, osUnitaryGroup D r y) = L (osUnitaryGroup D t x - x)
  rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), map_sub, comm]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun r _ => hd r) ((L.continuous.comp hc).intervalIntegrable _ _)
  rw [osUnitaryGroup_zero, LinearIsometryEquiv.coe_refl, id_eq] at h
  exact h

/-- The strong Schrödinger equation at every real time, for every vector
in the Euclidean generator domain. -/
theorem osUnitaryGroup_hasDerivAt (v : osHamDomain D) (t : ℝ) :
    HasDerivAt (fun r : ℝ => osUnitaryGroup D r (v : OSHilbert D.B))
      (-Complex.I • osUnitaryGroup D t (osHam D v)) t := by
  have h := ((osUnitaryGroup_strong_continuous D (-Complex.I • osHam D v)).integral_hasStrictDerivAt
    0 t).hasDerivAt.add_const (v : OSHilbert D.B)
  rw [map_smul] at h
  simpa only [osUnitaryGroup_integral, sub_add_cancel] using h

/-- **Stone generator identification** for this reconstruction. The strong
derivative at zero is `-i w` precisely when the Euclidean right derivative
is `-w`. Both implications use only the original OS data. -/
theorem osUnitaryGroup_hasDerivAt_zero_iff (v w : OSHilbert D.B) :
    HasDerivAt (fun t : ℝ => osUnitaryGroup D t v) (-Complex.I • w) 0 ↔
      HasDerivWithinAt (fun t : ℝ => osTransfer D t.toNNReal v) (-w) (Set.Ici 0) 0 := by
  haveI := osHilbert_isScalarTower D.B
  constructor
  · intro h
    refine (osTransfer_hasDerivWithinAt_iff D v w).mpr fun s hs => ?_
    have h' := ((osTransfer D s.toNNReal).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    have he := (osTransfer_osUnitaryGroup_hasDerivAt_zero D v hs).unique h'
    change Complex.I • _ = osTransfer D s.toNNReal (-Complex.I • w) at he
    rw [map_smul, neg_smul, ← smul_neg] at he
    exact smul_right_injective _ Complex.I_ne_zero he
  · intro h
    let x : osHamDomain D := ⟨v, w, h⟩
    have h' := osUnitaryGroup_hasDerivAt D x 0
    rw [osHam_eq_of_hasDerivWithinAt D x h, osUnitaryGroup_zero, LinearIsometryEquiv.coe_refl,
      id_eq] at h'
    exact h'

/-- Equality of the strong real-time generator domain and the Layer 3 domain. -/
theorem osUnitaryGroup_differentiableAt_zero_iff (v : OSHilbert D.B) :
    DifferentiableAt ℝ (fun t : ℝ => osUnitaryGroup D t v) 0 ↔ v ∈ osHamDomain D := by
  constructor
  · intro h
    let y := deriv (fun t : ℝ => osUnitaryGroup D t v) 0
    refine ⟨Complex.I • y, (osUnitaryGroup_hasDerivAt_zero_iff D v _).mp ?_⟩
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact h.hasDerivAt
  · rintro ⟨w, hw⟩
    exact ((osUnitaryGroup_hasDerivAt_zero_iff D v w).mpr hw).differentiableAt

/-- The domain is invariant under real time and the Hamiltonian commutes
with the group there. -/
theorem osHam_osUnitaryGroup (v : osHamDomain D) (t : ℝ) :
    ∃ h : osUnitaryGroup D t (v : OSHilbert D.B) ∈ osHamDomain D,
      osHam D ⟨osUnitaryGroup D t v, h⟩ = osUnitaryGroup D t (osHam D v) := by
  have hd : HasDerivAt (fun r : ℝ => osUnitaryGroup D r (v : OSHilbert D.B))
      (-Complex.I • osUnitaryGroup D t (osHam D v)) (0 + t) := by
    rw [zero_add]
    exact osUnitaryGroup_hasDerivAt D v t
  have h := (osUnitaryGroup_hasDerivAt_zero_iff D (osUnitaryGroup D t v)
    (osUnitaryGroup D t (osHam D v))).mp
      ((hd.comp_add_const 0 t).congr_of_eventuallyEq
        (Eventually.of_forall fun r => (osUnitaryGroup_add D r t v).symm))
  exact ⟨⟨_, h⟩, osHam_eq_of_hasDerivWithinAt D _ h⟩

/-! ## The strength of the clustering assumption and an attained gap -/

/-- The precise cost of the gap input in this abstract setting. The transfer
bound recovers clustering with a single choice of constant for each observable
at all times, by taking the first power of each transfer. -/
theorem osExpClustering_iff_transfer_gap (m : ℝ) :
    OSExpClustering D m ↔ 0 < m ∧ ∀ t : NNReal,
      ‖projectedTransferC (osTransfer D t) (osVacuum D)‖ ≤ Real.exp (-m * (t : ℝ)) := by
  refine ⟨fun h => ⟨h.mass_pos, osTransfer_projected_norm_le h⟩, ?_⟩
  rintro ⟨hm, hg⟩
  refine ⟨hm, fun f => ⟨2 * ‖osEmbed D.B f‖ ^ 2, fun t => ?_⟩⟩
  have h := connCorrC_le_of_gap (osTransfer_vacuumTransferC D t) (hg t) (osEmbed D.B f) 1
  simpa only [connCorrC_osTransfer, one_smul, pow_one] using h

/-- A transfer eigenvector with rate `μ` belongs to the Hamiltonian domain
and has energy `μ`. -/
theorem osHam_eigen_of_osTransfer {μ : ℝ} (v : OSHilbert D.B)
    (hv : ∀ t : NNReal, osTransfer D t v = (Real.exp (-(μ * (t : ℝ))) : ℂ) • v) :
    ∃ h : v ∈ osHamDomain D, osHam D ⟨v, h⟩ = (μ : ℂ) • v := by
  haveI := osHilbert_isScalarTower D.B
  have he : HasDerivAt (fun r : ℝ => (Real.exp (-(μ * r)) : ℂ)) (-(μ : ℂ)) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul μ).neg.exp).ofReal_comp
  have hd : HasDerivAt (fun r : ℝ => (Real.exp (-(μ * r)) : ℂ) • v) (-((μ : ℂ) • v)) 0 := by
    simpa using he.smul (hasDerivAt_const (0 : ℝ) v)
  have heq (r : ℝ) (hr : 0 ≤ r) :
      osTransfer D r.toNNReal v = (Real.exp (-(μ * r)) : ℂ) • v := by
    rw [hv, Real.coe_toNNReal r hr]
  have h := hd.hasDerivWithinAt.congr (f₁ := fun r : ℝ => osTransfer D r.toNNReal v)
    (s := Set.Ici 0) heq (heq 0 le_rfl)
  exact ⟨⟨_, h⟩, osHam_eq_of_hasDerivWithinAt D _ h⟩

/-- For every positive mass the two-level realization has a unit vector
orthogonal to the vacuum at the lower edge of the Hamiltonian gap. Its
real-time derivative has the prescribed sign and is nonzero. -/
theorem twoLevelData_stone_gap {m : ℝ} (hm : 0 < m) :
    let E := twoLevelData m hm.le
    OSExpClustering E m ∧ OSTimeEvolutionGapPackage E m ∧ IsSelfAdjoint (osHamiltonian E) ∧
    ∃ e : osHamDomain E, ‖(e : OSHilbert E.B)‖ = 1 ∧
      ⟪osVacuum E, (e : OSHilbert E.B)⟫_ℂ = 0 ∧
      osHam E e = (m : ℂ) • (e : OSHilbert E.B) ∧
      HasDerivAt (fun t : ℝ => osUnitaryGroup E t (e : OSHilbert E.B))
        ((-Complex.I * (m : ℂ)) • (e : OSHilbert E.B)) 0 ∧
      (-Complex.I * (m : ℂ)) • (e : OSHilbert E.B) ≠ 0 := by
  let E := twoLevelData m hm.le
  obtain ⟨he, hH⟩ := osHam_eigen_of_osTransfer E (twoLevelExcited m hm.le)
    (twoLevel_osTransfer_excited m hm.le)
  let e : osHamDomain E := ⟨twoLevelExcited m hm.le, he⟩
  refine ⟨twoLevelData_expClustering hm, twoLevelData_timeEvolutionGapPackage hm,
    osHamiltonian_isSelfAdjoint E, e, twoLevelExcited_norm m hm.le,
    twoLevelExcited_orth m hm.le, hH, ?_, ?_⟩
  · have h := osUnitaryGroup_hasDerivAt E e 0
    rw [osUnitaryGroup_zero, LinearIsometryEquiv.coe_refl, id_eq, show osHam E e =
      (m : ℂ) • (e : OSHilbert E.B) from hH, smul_smul] at h
    exact h
  · have hne : (e : OSHilbert E.B) ≠ 0 := norm_ne_zero_iff.mp
      ((twoLevelExcited_norm m hm.le).trans_ne one_ne_zero)
    exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hm.ne')) hne

end YangMills.OS
