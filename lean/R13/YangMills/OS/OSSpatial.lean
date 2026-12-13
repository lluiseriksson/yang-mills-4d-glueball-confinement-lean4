import YangMills.OS.WilsonField
import YangMills.OS.OSStone

/-!
# Lattice translations on the OS completion

Translation covariance of the transfer and invariance of the vacuum are inputs.
Domain invariance, commutation with real time, and the exclusion region for
joint approximate energies and lattice characters are consequences. No
relativistic dispersion, joint projection-valued measure or locality is assumed
or obtained. M4, M5 and Clay remain open.
-/

noncomputable section
namespace YangMills.OS
open scoped InnerProductSpace
open Filter Topology

/-- An extension of OS data by spatial translations on the completed space.
Time-only data are still usable without a choice of spatial dimension. -/
structure SpatialOSData (A : Type*) [AddCommGroup A] [Module ℂ A] (d : ℕ)
    extends OSData A where
  V : Lattice d → OSHilbert B ≃ₗᵢ[ℂ] OSHilbert B
  zero : ∀ v, V 0 v = v
  add : ∀ a b v, V (a + b) v = V a (V b v)
  vac_fixed : ∀ a, V a (osVacuum toOSData) = osVacuum toOSData
  transfer : ∀ a t v, osTransfer toOSData t (V a v) = V a (osTransfer toOSData t v)

namespace SpatialOSData

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {d : ℕ} (S : SpatialOSData A d)

local notation "D" => S.toOSData
local notation "K" => OSHilbert S.B
local notation "Ω" => osVacuum S.toOSData

theorem commute (a b : Lattice d) (v : K) :
    S.V a (S.V b v) = S.V b (S.V a v) := by
  rw [← S.add, add_comm, S.add]

theorem cancel (a : Lattice d) (v : K) : S.V (-a) (S.V a v) = v := by
  rw [← S.add, neg_add_cancel, S.zero]

theorem vacuum_component (a : Lattice d) (v : K) :
    ⟪Ω, S.V a v⟫_ℂ = ⟪Ω, v⟫_ℂ := by
  simpa only [S.vac_fixed] using (S.V a).inner_map_map Ω v

theorem gap_space (a : Lattice d) (v : K) :
    ⟪Ω, S.V a v⟫_ℂ = 0 ↔ ⟪Ω, v⟫_ℂ = 0 := by rw [S.vacuum_component]

theorem projected (a : Lattice d) (t : NNReal) (v : K) :
    projectedTransferC (osTransfer D t) Ω (S.V a v) =
      S.V a (projectedTransferC (osTransfer D t) Ω v) := by
  rw [projectedTransferC_apply, projectedTransferC_apply, S.transfer,
    S.vacuum_component, map_sub, map_smul, S.vac_fixed]

/-- Spatial translations also commute with the bounded inverse on the
vacuum complement throughout its proved half-plane. -/
theorem resolvent {m : ℝ} (hc : OSExpClustering D m) {z : ℂ} (hz : -m < z.re)
    (a : Lattice d) (v : K) :
    osProjectedResolvent D hc z (S.V a v) = S.V a (osProjectedResolvent D hc z v) := by
  rw [osProjectedResolvent_apply hc hz, osProjectedResolvent_apply hc hz]
  simp_rw [S.projected, ← map_smul]
  exact (S.V a).toLinearIsometry.integral_comp_comm _

/-- Equality on the graph of the self-adjoint operator, with the domain
membership proof for the translated vector. -/
theorem hamiltonian (a : Lattice d) (v : osHamDomain D) :
    ∃ h : S.V a v.val ∈ (osHamiltonian D).domain,
      osHamiltonian D ⟨S.V a v.val, h⟩ = S.V a (osHamiltonian D v) := by
  haveI := osHilbert_isScalarTower S.B
  have h := (((S.V a).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt 0 (osHam_hasDerivWithinAt D v)
  change HasDerivWithinAt (fun t : ℝ => S.V a (osTransfer D t.toNNReal v.val))
    (S.V a (-osHam D v)) (Set.Ici 0) 0 at h
  rw [map_neg] at h
  have hv := h.congr (f₁ := fun t : ℝ => osTransfer D t.toNNReal (S.V a v.val))
    (fun t _ => S.transfer a _ _) (S.transfer a _ _)
  exact ⟨⟨_, hv⟩, osHam_eq_of_hasDerivWithinAt D _ hv⟩

theorem domain_iff (a : Lattice d) (v : K) :
    S.V a v ∈ (osHamiltonian D).domain ↔ v ∈ (osHamiltonian D).domain := by
  refine ⟨fun h => ?_, fun h => (S.hamiltonian a ⟨v,h⟩).choose⟩
  have hm : S.V (-a) (S.V a v) ∈ (osHamiltonian D).domain :=
    (S.hamiltonian (-a) ⟨_,h⟩).choose
  rwa [S.cancel] at hm

theorem holomorphic (a : Lattice d) {z : ℂ} (_hz : 0 < z.re) (v : K) :
    osHolomorphicSemigroup D z (S.V a v) = S.V a (osHolomorphicSemigroup D z v) := by
  have hc : Commute (osTransfer D 1) (S.V a).toLinearIsometry.toContinuousLinearMap :=
    ContinuousLinearMap.ext (S.transfer a 1)
  exact DFunLike.congr_fun ((osTransfer_isSelfAdjoint D 1).commute_cfc hc (cpowKernelC z)).eq v

theorem real_time (a : Lattice d) (t : ℝ) (v : K) :
    osUnitaryGroup D t (S.V a v) = S.V a (osUnitaryGroup D t v) := by
  apply osTransfer_injective D (Real.toNNReal 1)
  rw [(osWickRotation_factorization D _ one_pos t).1, S.transfer,
    (osWickRotation_factorization D _ one_pos t).1, S.holomorphic a (by simp)]

/-- Joint Euclidean translations, including the time-zero face. -/
def euclidean (p : Lattice d × NNReal) : K →L[ℂ] K :=
  (S.V p.1).toLinearIsometry.toContinuousLinearMap.comp (osTransfer D p.2)

theorem euclidean_zero : S.euclidean 0 = 1 := by
  ext v
  change S.V 0 (osTransfer D 0 v) = v
  rw [S.zero, osTransfer_zero, ContinuousLinearMap.one_apply]

theorem euclidean_add (p q : Lattice d × NNReal) :
    S.euclidean (p + q) = S.euclidean p * S.euclidean q := by
  ext v
  change S.V (p.1 + q.1) (osTransfer D (p.2 + q.2) v) =
    S.V p.1 (osTransfer D p.2 (S.V q.1 (osTransfer D q.2 v)))
  rw [S.add, osTransfer_add_apply, S.transfer]

theorem euclidean_contraction (p : Lattice d × NNReal) : ‖S.euclidean p‖ ≤ 1 := by
  refine (S.euclidean p).opNorm_le_bound zero_le_one fun v => ?_
  change ‖S.V p.1 (osTransfer D p.2 v)‖ ≤ 1 * ‖v‖
  rw [LinearIsometryEquiv.norm_map, one_mul]
  exact norm_osTransfer_apply_le D p.2 v

theorem euclidean_vac (p : Lattice d × NNReal) : S.euclidean p Ω = Ω := by
  change S.V p.1 (osTransfer D p.2 Ω) = Ω
  rw [osTransfer_vac, S.vac_fixed]

theorem euclidean_gap {m : ℝ} (hc : OSExpClustering D m) (p : Lattice d × NNReal)
    (v : K) (hv : ⟪Ω, v⟫_ℂ = 0) :
    ‖S.euclidean p v‖ ≤ Real.exp (-m * (p.2 : ℝ)) * ‖v‖ := by
  change ‖S.V p.1 (osTransfer D p.2 v)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact osTransfer_norm_le_of_orth hc _ _ hv

/-- Joint unitary translations in real time. -/
def spacetime (p : Lattice d × ℝ) : K ≃ₗᵢ[ℂ] K :=
  (osUnitaryGroup D p.2).trans (S.V p.1)

theorem spacetime_zero (v : K) : S.spacetime 0 v = v := by
  change S.V 0 (osUnitaryGroup D 0 v) = v
  rw [S.zero, osUnitaryGroup_zero]
  rfl

theorem spacetime_add (p q : Lattice d × ℝ) (v : K) :
    S.spacetime (p + q) v = S.spacetime p (S.spacetime q v) := by
  change S.V (p.1 + q.1) (osUnitaryGroup D (p.2 + q.2) v) =
    S.V p.1 (osUnitaryGroup D p.2 (S.V q.1 (osUnitaryGroup D q.2 v)))
  rw [S.add, osUnitaryGroup_add, S.real_time]

theorem spacetime_vac (p : Lattice d × ℝ) : S.spacetime p Ω = Ω := by
  change S.V p.1 (osUnitaryGroup D p.2 Ω) = Ω
  rw [osUnitaryGroup_vac, S.vac_fixed]

theorem euclidean_continuous (v : K) : Continuous (fun p => S.euclidean p v) := by
  haveI : DiscreteTopology (Lattice d) := inferInstance
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := (S.V p.1).continuous.comp
    ((osTransfer_strong_continuous D v).comp (continuous_snd (X := Lattice d)))
  refine h.continuousAt.congr ?_
  filter_upwards [continuousAt_fst.eventually (show ∀ᶠ a in 𝓝 p.1, a = p.1 by simp [nhds_discrete])] with q hq
  change S.V p.1 (osTransfer D q.2 v) = S.V q.1 (osTransfer D q.2 v)
  rw [show q.1 = p.1 from hq]

theorem spacetime_continuous (v : K) : Continuous (fun p => S.spacetime p v) := by
  haveI : DiscreteTopology (Lattice d) := inferInstance
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := (S.V p.1).continuous.comp
    ((osUnitaryGroup_strong_continuous D v).comp (continuous_snd (X := Lattice d)))
  refine h.continuousAt.congr ?_
  filter_upwards [continuousAt_fst.eventually (show ∀ᶠ a in 𝓝 p.1, a = p.1 by simp [nhds_discrete])] with q hq
  change S.V p.1 (osUnitaryGroup D q.2 v) = S.V q.1 (osUnitaryGroup D q.2 v)
  rw [show q.1 = p.1 from hq]

/-- The spatial dual is described by circle-valued characters. One sequence
of unit domain vectors approximates the energy and every translation. -/
def JointSpectrum (χ : AddChar (Lattice d) Circle) (E : ℝ) : Prop :=
  ∃ u : ℕ → osHamDomain D, (∀ n, ‖(u n).val‖ = 1) ∧
    Tendsto (fun n => osHam D (u n) - (E : ℂ) • (u n).val) atTop (𝓝 0) ∧
    ∀ a, Tendsto (fun n => S.V a (u n).val - (χ a : ℂ) • (u n).val) atTop (𝓝 0)

theorem vacuum_spectrum : S.JointSpectrum 0 0 := by
  refine ⟨fun _ => ⟨Ω, osVacuum_mem_osHamDomain D⟩, fun _ => osVacuum_norm D, ?_, fun a => ?_⟩
  · simp only [osHam_vacuum, Complex.ofReal_zero, zero_smul, sub_zero]
    exact tendsto_const_nhds
  · simp [S.vac_fixed]

/-- Below the clustering rate the only joint approximate spectral point
is the vacuum, at zero energy and the trivial lattice character. -/
theorem joint_gap {m E : ℝ} (hc : OSExpClustering D m) {χ : AddChar (Lattice d) Circle}
    (h : S.JointSpectrum χ E) : (χ = 0 ∧ E = 0) ∨ m ≤ E := by
  obtain ⟨u, hu, he, hx⟩ := h
  by_cases h0 : χ = 0 ∧ E = 0
  · exact Or.inl h0
  right
  by_contra! hlt
  let c (n : ℕ) := ⟪Ω, (u n).val⟫_ℂ
  have ha : ∃ z : ℂ, z ≠ 0 ∧ Tendsto (fun n => z * c n) atTop (𝓝 0) := by
    by_cases hE : E = 0
    · have hχ : ∃ a, (χ a : ℂ) ≠ 1 := by
        by_contra! hh
        exact h0 ⟨AddChar.ext _ _ fun a => Subtype.ext (hh a), hE⟩
      obtain ⟨a,ha⟩ := hχ
      refine ⟨1 - χ a, sub_ne_zero.mpr ha.symm, ?_⟩
      simpa only [inner_sub_right, inner_smul_right, S.vacuum_component, inner_zero_right,
        sub_mul, one_mul, c] using
        (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) (hx a)
    · refine ⟨-(E : ℂ), neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hE), ?_⟩
      simpa only [inner_sub_right, inner_smul_right, inner_osVacuum_osHam, inner_zero_right,
        zero_sub, neg_mul, c] using (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) he
  obtain ⟨z,hz,hzc⟩ := ha
  have hc0 : Tendsto c atTop (𝓝 0) := by
    simpa only [inv_mul_cancel_left₀ hz, mul_zero] using hzc.const_mul z⁻¹
  let w : osHamDomain D := ⟨Ω, osVacuum_mem_osHamDomain D⟩
  let v (n : ℕ) : osHamDomain D := u n - c n • w
  have hv (n : ℕ) : ⟪Ω, (v n).val⟫_ℂ = 0 := by
    change ⟪Ω, (u n).val - c n • Ω⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, inner_osVacuum_self, mul_one, sub_self]
  have hw : Tendsto (fun n => c n • Ω) atTop (𝓝 0) := by
    simpa only [zero_smul] using hc0.smul (tendsto_const_nhds (x := Ω))
  have hr : Tendsto (fun n => osHam D (v n) + (-(E : ℂ)) • (v n).val) atTop (𝓝 0) := by
    have hr' := he.add (hw.const_smul (E : ℂ))
    rw [smul_zero, add_zero] at hr'
    refine hr'.congr' (Eventually.of_forall fun n => ?_)
    simp only [v, w, map_sub, map_smul, osHam_vacuum, smul_zero, sub_zero,
      Submodule.coe_sub, Submodule.coe_smul_of_tower, neg_smul, smul_sub]
    abel
  have hres := ((osProjectedResolvent D hc (-(E : ℂ))).continuous.tendsto 0).comp hr
  have hneg : -m < (-(E : ℂ)).re := by simpa using hlt
  have hv0 : Tendsto (fun n => (v n).val) atTop (𝓝 0) := by
    simpa only [Function.comp_def, osProjectedResolvent_left_inv hc hneg _ (hv _), map_zero]
      using hres
  have ht : Tendsto (fun n => (u n).val) atTop (𝓝 0) := by
    simpa only [v, w, Submodule.coe_sub, Submodule.coe_smul_of_tower, sub_add_cancel,
      add_zero] using hv0.add hw
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [hu, norm_zero] using ht.norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end SpatialOSData
end YangMills.OS
