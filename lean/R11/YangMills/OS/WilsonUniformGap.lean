import YangMills.OS.WilsonClusterSwap
import YangMills.OS.WilsonSpatialCube

/-!
# Uniform strong-coupling gap from the two-copy expansion

A bound on the weighted incidence at one spatial link suffices. For
plaquettes with at most four links and at most d faces through a link
one may take L = 1 + 4d. No bound on the number of links is used.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice Slice.Ground TemporalClusters Filter
open scoped WilsonCylinder

variable (G : SpatialGraph) [DecidableEq G.E] {k L : ℕ} [NeZero k] {β : ℝ}

def clusterRate (L : ℕ) (β : ℝ) : ℝ := 4 * L * (Real.exp (4*β) - 1)

/-- The prefactor can grow with the number of links and the test norm.
The power is controlled entirely by local geometry. -/
theorem sun_graph_cluster_bound (hL : ∀ e, G.load e ≤ L) (hb : 0 ≤ β)
    (f : G.invariant k) (n : ℕ) :
    |G.endpointCov hb f n| ≤
      (‖f.val‖ + ‖f.val‖) * ‖f.val‖ * Fintype.card G.E * clusterRate L β ^ n := by
  let R := G.ground k hb
  have hd : 0 ≤ Real.exp (4*β) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have h := integral_bound G.support G.time (G.doubleHaar k n) G.time_step
    (G.degree_bound hL) (by positivity) (n := n) (fun e => (Fin.last n,e)) (fun e => le_rfl)
    (G.boundary hb) (difference f.val) (G.activity β)
    (G.boundary_continuous hb) (by unfold difference; fun_prop) (G.activity_continuous β)
    (G.boundary_nonneg hb) (by positivity) (difference_bound f.val)
    hd (G.activity_range hb) (G.disconnected_cancel hb f)
  simp_rw [G.double_weight] at h
  rw [G.endpointCov_eq, observable, ← R.doubled_pair n f (G.insert hb f) rfl]
  unfold doubleHaar at h
  rw [integral_prod_mul (R.density (n := n)) R.density, R.density_mass,one_mul,mul_one] at h
  exact h

theorem clusterRate_pos (hL : 0 < L) (hb : 0 < β) : 0 < clusterRate L β :=
  mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

/-- The gap follows from cluster decay at the same rate, with no prefactor. -/
theorem sun_graph_strong_gap (hL : ∀ e, G.load e ≤ L) (hpos : 0 < L) (hb : 0 < β)
    (hr : clusterRate L β < 1) (k : ℕ) [NeZero k] :
    TransferGap (G.transfer k hb.le) (G.vacuum k hb.le) (clusterRate L β) := by
  have ht := (G.ground k hb.le).vacuum_transfer
  refine ht.gap (G.positive k hb) (ht.gap_of_total_even (clusterRate_pos hpos hb)
    (G.observable hb.le) ((G.observable_dense k hb.le).mono (Submodule.subset_span)) ?_) hr
  intro f
  refine ⟨(‖f.val‖ + ‖f.val‖) * ‖f.val‖ * Fintype.card G.E,Eventually.of_forall fun n => ?_⟩
  rw [← G.endpointCov_eq]
  exact G.sun_graph_cluster_bound hL hb.le f _

def window (L : ℕ) := Real.log (1 + 1 / (8 * (L : ℝ))) / 4

theorem window_pos (hL : 0 < L) : 0 < window L :=
  div_pos (Real.log_pos (lt_add_of_pos_right _ (by positivity))) (by norm_num)

theorem clusterRate_le_half (hL : 0 < L) (hb : β ≤ window L) :
    clusterRate L β ≤ 1/2 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have he : Real.exp (4*β) ≤ 1 + 1 / (8 * (L : ℝ)) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    unfold window at hb
    linarith
  unfold clusterRate
  calc
    _ ≤ 4 * (L : ℝ) * (1 / (8 * L)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp; ring

/-- A common window and a common mass log 2, for any family of graphs
with a common incidence bound. No decay or identification hypothesis. -/
theorem sun_uniform_strong_gap {I : Type*} (graphs : I → SpatialGraph)
    [∀ i, DecidableEq (graphs i).E] (hpos : 0 < L)
    (hL : ∀ i e, (graphs i).load e ≤ L) (k : ℕ) [NeZero k] (hb : 0 < β) (hw : β ≤ window L) :
    ∀ i, TransferGap ((graphs i).transfer k hb.le) ((graphs i).vacuum k hb.le) (1/2) := by
  have hm : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.exp (-Real.log 2) = 1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]
  rw [← he]
  refine uniform_gap_of_gibbs_decay graphs hb hm ?_
  intro i f
  refine ⟨(‖f.val‖ + ‖f.val‖) * ‖f.val‖ * Fintype.card (graphs i).E,
    Eventually.of_forall fun n => ?_⟩
  rw [mul_comm (-Real.log 2),Real.exp_nat_mul,he]
  exact ((graphs i).sun_graph_cluster_bound (hL i) hb.le f n).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (clusterRate_pos hpos hb).le (clusterRate_le_half hpos hw) n)
      (by positivity))

end YangMills.OS.SpatialGraph
