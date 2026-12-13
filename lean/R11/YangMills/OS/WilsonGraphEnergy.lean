import YangMills.OS.OSRealEnergy
import YangMills.OS.WilsonGraphWindows

/-!
# Unbounded OS generators for cyclic Wilson graphs

For a fixed graph the normalized kernel is bounded. Its quadratic forms on
the disjoint physical windows tend to zero. A finite upper bound on the
energy form would preclude this even at time one.
-/

noncomputable section
namespace YangMills.OS
open Filter Topology
open scoped InnerProductSpace

namespace SpatialGraph
open Windows
open scoped WilsonCylinder

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β q : ℝ}

theorem graph_unbounded (hc : G.HasCycle) (hk : 2 ≤ k) (hb : 0 ≤ β)
    (R : RealStep (G.Hilbert k) q) (hT : R.T = G.transfer k hb) (C : ℝ) :
    ∃ v : osHamDomain R.data, C * ‖v.val‖^2 < (⟪v.val,osHam R.data v⟫_ℂ).re := by
  obtain ⟨f,ho,hf⟩ := G.orthonormal_nonneg hc hk
  have ht := (ho.inner_products_summable (G.constant k)).tendsto_atTop_zero
  have hz := ht.const_mul ‖(G.ground k hb).normalized‖
  rw [mul_zero] at hz
  refine R.unbounded_of_small _ ho.norm_eq_one _ hz (fun i => ?_) C
  rw [hT]
  exact G.transfer_upper hb (f i) (hf i)

end SpatialGraph
end YangMills.OS
