import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Discrete concavity and asymptotic slopes

For a concave sequence through the origin with a linear lower bound,
both the averages and the first differences decrease to the same finite
limit. The liminf is taken over all natural indices.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open Filter Topology

/-- A positive first moment propagates through log-convexity. -/
theorem moment_lower {u : ℕ → ℝ} (hz : u 0 = 1) (hp : 0 < u 1)
    (hc : ∀ n, u (n+1)^2 ≤ u n * u (n+2)) (n : ℕ) :
    u 1 ^ n ≤ u n := by
  suffices u 1 ^ n ≤ u n ∧ u 1 * u n ≤ u (n+1) from this.1
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    have hn := lt_of_lt_of_le (pow_pos hp n) ih.1
    have hn' := lt_of_lt_of_le (mul_pos hp hn) ih.2
    constructor
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih.1 hp.le).trans ih.2
    · apply le_of_mul_le_mul_left _ hn
      rw [← mul_assoc,mul_comm (u n)]
      exact (mul_le_mul_of_nonneg_right ih.2 hn'.le).trans (by rw [← sq]; exact hc n)

/-- Concavity on the nonnegative integers with a common lower bound on
all slopes from zero. -/
structure ConcaveCost (u : ℕ → ℝ) (c : ℝ) : Prop where
  zero : u 0 = 0
  concave : ∀ n, u (n+2) - u (n+1) ≤ u (n+1) - u n
  lower : ∀ n, c * n ≤ u n

namespace ConcaveCost

variable {u : ℕ → ℝ} {c : ℝ} (h : ConcaveCost u c)
include h

theorem differences : Antitone (fun n => u (n+1) - u n) :=
  antitone_nat_of_succ_le h.concave

theorem step_le (n : ℕ) : (u (n+1) - u n) * n ≤ u n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    linarith only [ih,h.concave n,mul_le_mul_of_nonneg_right (h.concave n)
      (Nat.cast_nonneg (α := ℝ) n)]

theorem averages : Antitone (fun n : ℕ => u (n+1) / (↑(n+1 : ℕ) : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  dsimp only
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_succ (n+1)]
  linarith only [h.step_le (n+1)]

theorem average_limit : Tendsto (fun n : ℕ => u n / n) atTop
    (𝓝 (liminf (fun n : ℕ => u n / n) atTop)) := by
  have hb : BddBelow (Set.range fun n : ℕ => u (n+1) / (↑(n+1 : ℕ) : ℝ)) := by
    refine ⟨c,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (le_div_iff₀ (by positivity)).mpr (h.lower _)
  have ht := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => u n / n) 1).mp
    (tendsto_atTop_ciInf h.averages hb)
  rw [ht.liminf_eq]
  exact ht

theorem bounds (n : ℕ) (hn : 0 < n) :
    c ≤ liminf (fun m : ℕ => u m / m) atTop ∧
    liminf (fun m : ℕ => u m / m) atTop ≤ u n / n := by
  constructor
  · apply ge_of_tendsto h.average_limit
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (le_div_iff₀ (by positivity)).mpr (h.lower _)
  · apply le_of_tendsto h.average_limit
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain _|n := n
    · omega
    obtain _|m := m
    · omega
    exact h.averages (Nat.le_of_succ_le_succ hm)

theorem step_ge (n : ℕ) :
    liminf (fun m : ℕ => u m / m) atTop ≤ u (n+1) - u n := by
  let L := liminf (fun m : ℕ => u m / m) atTop
  let d := u (n+1) - u n
  have lo (m : ℕ) : L * m ≤ u m := by
    cases m with
    | zero => simp [h.zero]
    | succ m => exact (le_div_iff₀ (by positivity)).mp (h.bounds _ (Nat.succ_pos m)).2
  have hi (m : ℕ) : u (n+m) ≤ u n + d * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc,Nat.cast_succ,mul_add,mul_one]
      have hd : u (n+m+1) - u (n+m) ≤ d := h.differences (Nat.le_add_right n m)
      linarith only [ih,hd]
  by_contra! hlt
  have hd : 0 < L - d := sub_pos.mpr hlt
  obtain ⟨m,hm⟩ := exists_nat_gt ((u n - L * n) / (L - d))
  have hl := (lo (n+m)).trans (hi m)
  rw [Nat.cast_add] at hl
  linarith only [(div_lt_iff₀ hd).mp hm,hl]

theorem difference_limit : Tendsto (fun n => u (n+1) - u n) atTop
    (𝓝 (liminf (fun m : ℕ => u m / m) atTop)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.average_limit
    (Eventually.of_forall h.step_ge) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_div_iff₀ (by positivity)).mpr (h.step_le n)

end ConcaveCost
end YangMills.OS.SpatialGraph.Thermo
