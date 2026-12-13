import YangMills.OS.WilsonLocalLaw
import YangMills.OS.WilsonSeparation

/-! # Exponential clustering in all four Euclidean directions at once -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} {S T : Finset Point}

def mass₁ : ℝ := Real.log 2 / 2

theorem mass₁_pos : 0 < mass₁ := half_pos (Real.log_pos (by norm_num))

/-- A prefactor for a single observable, independent of the other
observable, displacement, color count and coupling. -/
def cost (S : Finset Point) (b : ℝ) :=
  2 * b * (S.card + 1 : ℝ) * Real.exp (mass₁ * (radius S + 1 : ℝ))

theorem cost_nonneg (S : Finset Point) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ cost S b := by
  unfold cost
  positivity

theorem to_exponential (S T : Finset Point) (d : ℕ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2 * b * c * S.card * (1/2 : ℝ)^((d - radius T - radius S)/2) ≤
    cost S b * cost T c * Real.exp (-mass₁ * d) := by
  let n := (d - radius T - radius S)/2
  have hd : (d : ℝ) ≤ 2 * n + radius S + radius T + 2 := by
    exact_mod_cast (show d ≤ 2*n + radius S + radius T + 2 by unfold n; omega)
  have he : (1/2 : ℝ)^n = Real.exp ((n : ℝ) * (-Real.log 2)) := by
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num),one_div]
  have hx : (n : ℝ) * (-Real.log 2) ≤
      mass₁ * (radius S + 1 : ℝ) + mass₁ * (radius T + 1 : ℝ) + -mass₁ * d := by
    have H := mul_le_mul_of_nonneg_left hd mass₁_pos.le
    unfold mass₁ at *
    linarith
  have hp : (S.card : ℝ) ≤ 2 * (S.card + 1 : ℝ) * (T.card + 1 : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card,Nat.cast_nonneg (α := ℝ) T.card]
  rw [he]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*b*c by positivity))
    (Real.exp_le_exp.mpr hx) (by positivity) (by positivity)).trans_eq ?_
  rw [Real.exp_add,Real.exp_add]
  unfold cost
  ring

variable [NeZero k] {β : ℝ} {hb : 0 < β} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {F G : C(Config k,ℝ)}

/-- The product is an ordinary, unreflected Euclidean correlation.
The shift acts on both spatial and temporal links. -/
theorem LocalLaw.cluster (h : LocalLaw β μ) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (hs : OnSites S F) (ht : OnSites T G) (z : Point) :
    |expect μ (fun w => F w * G (spacetimeShift z w)) - expect μ F * expect μ (shifted z G)| ≤
      cost S ‖F‖ * cost T ‖G‖ * Real.exp (-mass₁ * length₁ z) := by
  let n := (length₁ z - radius T - radius S)/2
  have hi (x) (hx : x ∈ S) : n ≤ depth (length₁ z - radius T) x :=
    Nat.div_le_div_right (Nat.sub_le_sub_left (le_radius hx) _)
  have H := (h.ball _).boundary_decay (h.ball _) hb hw hs (ht.shifted z) hi (outer_depth z T)
  refine H.trans (le_trans ?_ (to_exponential S T (length₁ z) (norm_nonneg F) (norm_nonneg G)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shifted_norm z G) (by positivity)) (by positivity)) (by positivity)

theorem Limit.cluster (L : Limit hb φ μ) (hw : β ≤ Real.log (393/392) / 4)
    (hs : OnSites S F) (ht : OnSites T G) (z : Point) :
    |expect μ (fun w => F w * G (spacetimeShift z w)) - expect μ F * expect μ G| ≤
      cost S ‖F‖ * cost T ‖G‖ * Real.exp (-mass₁ * length₁ z) := by
  have he : expect μ (shifted z G) = expect μ G := L.translations _ _ G G.continuous
  simpa only [he] using L.localLaw.cluster hb hw hs ht z

end YangMills.OS.SpatialGraph.Thermo
