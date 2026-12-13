import YangMills.OS.OSRealTranslations
import YangMills.OS.OSRealEnergy
import YangMills.OS.OSJointEvolution

/-!
# Spatial OS reconstruction with an unbounded generator

Bundle the time reconstruction with the graph of its self-adjoint
generator, the joint gap and the space-time action. The strong derivative
specifies the sign convention for real time.
-/

noncomputable section
namespace YangMills.OS
open scoped InnerProductSpace

theorem RealStep.Translations.kernel_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {q : ℝ} {d : ℕ} {R : RealStep H q} (S : R.Translations d) (a : Lattice d) :
    (∀ v, S.spatial.V a v = v) ↔ ∀ x, S.U a x = x := by
  constructor
  · intro h x
    exact R.embed_injective ((S.spatial_embed a x).symm.trans (h _))
  intro h v
  change S.dense.V a v = v
  refine (osEmbed_denseRange R.data.B).induction_on v (isClosed_eq (by fun_prop) continuous_id) ?_
  intro f
  obtain ⟨x,y,hf⟩ := R.split_test f
  have he (z : H) : S.dense.V a (R.embed z) = R.embed z :=
    (S.spatial_embed a z).trans (congrArg R.embed (h z))
  rw [hf, map_add, map_smul, he, he]

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {d : ℕ} (S : SpatialOSData A d)

local notation "D" => S.toOSData
local notation "K" => OSHilbert S.B

/-- Conditions certified together at a common lower bound m. -/
structure SpatialMassGap (m : ℝ) : Prop where
  clustering : OSExpClustering D m
  time : OSTimeEvolutionGapPackage D m
  selfAdjoint : IsSelfAdjoint (osHamiltonian D)
  dense : Dense ((osHamiltonian D).domain : Set K)
  proper : (osHamiltonian D).domain ≠ ⊤
  unbounded : ∀ C : ℝ, ∃ v : osHamDomain D, C * ‖v.val‖^2 < (⟪v.val,osHam D v⟫_ℂ).re
  infinite : ¬ FiniteDimensional ℂ K
  generator : ∀ (v : osHamDomain D) (t : ℝ),
    HasDerivAt (fun r : ℝ => osUnitaryGroup D r v.val)
      (-Complex.I • osUnitaryGroup D t (osHam D v)) t
  exactDomain : ∀ v : K,
    DifferentiableAt ℝ (fun t : ℝ => osUnitaryGroup D t v) 0 ↔ v ∈ (osHamiltonian D).domain
  hamiltonian : ∀ a (v : osHamDomain D), ∃ h : S.V a v.val ∈ (osHamiltonian D).domain,
    osHamiltonian D ⟨S.V a v.val,h⟩ = S.V a (osHamiltonian D v)
  real_time : ∀ a t v, osUnitaryGroup D t (S.V a v) = S.V a (osUnitaryGroup D t v)
  joint_gap : ∀ {χ E}, S.JointSpectrum χ E → (χ = 0 ∧ E = 0) ∨ m ≤ E

theorem SpatialOSData.massive {m : ℝ} (hc : OSExpClustering D m)
    (hu : ∀ C : ℝ, ∃ v : osHamDomain D, C * ‖v.val‖^2 < (⟪v.val,osHam D v⟫_ℂ).re) :
    SpatialMassGap S m := by
  have hp := osHamDomain_ne_top_of_unbounded D hu
  exact ⟨hc, os_time_translation_reconstruction_of_expClustering hc,
    osHamiltonian_isSelfAdjoint D, osHamDomain_dense D, hp, hu, os_infinite_of_proper_domain D hp,
    osUnitaryGroup_hasDerivAt D, osUnitaryGroup_differentiableAt_zero_iff D,
    S.hamiltonian, S.real_time, S.joint_gap hc⟩

end YangMills.OS
