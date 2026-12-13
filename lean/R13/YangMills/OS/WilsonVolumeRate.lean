import YangMills.OS.WilsonVolumeBall
import YangMills.OS.WilsonUniqueness

/-! # A quantitative spatial thermodynamic limit for local tests -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {N k r n : ℕ} [NeZero N] [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

omit [NeZero k] in
theorem read_truncate (m : ℕ) (w : Config k) (x : Point) :
    read (truncate m w) x = if x ∈ box m then read w x else 1 := rfl

theorem energy_truncate {z : Point} (hz : length₁ z ≤ r) (w : Config k) :
    energy (roots z) (truncate (r+2) w) = energy (roots z) w := by
  refine sum_congr rfl fun a ha => action_local a fun x hx => ?_
  have h := length₁_stencil (mem_roots.mp ha) hx
  rw [read_truncate,if_pos (mem_box (by omega))]

/-- Restrict the periodic configuration to a box and set the unused
links to the identity. Its interior still satisfies the exact local law. -/
theorem volume_ball (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (hN : 2*(r+2) < N) : BallLaw β
      ((volume k hb.le N).map (continuous_truncate (r+2)).measurable.aemeasurable) r := by
  intro z hz b F hf
  have he (w : Config k) :
      truncate (r+2) (spacetimeShift (-z) (periodic (originMove N b) * spacetimeShift z w)) =
        pin z b * truncate (r+2) w := by
    have hm : z ∈ box (r+2) := mem_box (by omega)
    apply read_ext
    intro x
    by_cases hx : x ∈ box (r+2)
    · rw [read_truncate,if_pos hx,update_inside b w hN hx hm,read_mul,read_mul,read_truncate,
        if_pos hx]
    · have hne : x ≠ z := fun h => hx (h.symm ▸ hm)
      simp [read_truncate,hx,read_mul,read_pin,hne]
  rw [expect_map _ (continuous_truncate _) (F := fun w =>
      Real.exp (-(β * energy (roots z) w)) * F (pin z b * w)) (by fun_prop),
    expect_map _ (continuous_truncate _) (F := fun w =>
      Real.exp (-(β * energy (roots z) w)) * F w) (by fun_prop)]
  simp only [energy_truncate hz,← he]
  exact volume_update hk hb hw (by omega) z b (fun w => F (truncate (r+2) w)) (by fun_prop)

/-- The side N is the actual spatial period. A margin of four more
lattice spacings in N buys one further power of 1/2. -/
theorem Limit.volume_rate (L : Limit hb φ μ) (hk : 2 ≤ k) (hw : β ≤ Real.log (393/392) / 4)
    {S : Finset Point} {F : C(Config k,ℝ)} (hs : OnSites S F)
    (hN : 2*(radius S + 2*n + 2) < N) :
    |expect (volume k hb.le N) F - expect μ F| ≤ 2 * ‖F‖ * S.card * (1/2 : ℝ)^n := by
  have h := (volume_ball hk hb hw hN).compare (L.localLaw.ball _) hb hw hs
  have he (w : Config k) : F (truncate (radius S + 2*n + 2) w) = F w := by
    refine hs _ _ fun x hx => ?_
    have := le_radius hx
    rw [read_truncate,if_pos (mem_box (by omega))]
  rw [expect_map _ (continuous_truncate _) F.continuous] at h
  simpa only [he] using h

end YangMills.OS.SpatialGraph.Thermo
