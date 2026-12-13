import YangMills.OS.WilsonWords
import YangMills.OS.WilsonSpaceTimeDecay
import YangMills.OS.WilsonUniqueness

/-! # Full convergence and spacetime clustering for complex Wilson cylinders -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {S T : Finset Point} {F G : C(Config k,ℂ)}

def costℂ (S : Finset Point) (F : C(Config k,ℂ)) :=
  cost S ‖realPart F‖ + cost S ‖imagPart F‖

theorem Limit.full_complex (L : Limit hb φ μ) (hk : 2 ≤ k) (hw : β ≤ Real.log (393/392) / 4)
    (F : Config k → ℂ) (hf : Continuous F) :
    Tendsto (fun i => meanℂ (volume k hb.le (i+2)) F) atTop (𝓝 (meanℂ μ F)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (L.full hk hw).weak (BoundedContinuousFunction.mkOfCompact ⟨F,hf⟩)

theorem Limit.cluster_complex (L : Limit hb φ μ) (hw : β ≤ Real.log (393/392) / 4)
    (hs : OnSitesℂ S F) (ht : OnSitesℂ T G) (z : Point) :
    ‖meanℂ μ (fun w => F w * G (spacetimeShift z w)) - meanℂ μ F * meanℂ μ G‖ ≤
      costℂ S F * costℂ T G * Real.exp (-mass₁ * length₁ z) := by
  refine (Complex.norm_le_abs_re_add_abs_im (covarianceℂ μ F G z)).trans ?_
  rw [covarianceℂ_re,covarianceℂ_im]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  unfold covariance
  refine (add_le_add (add_le_add (L.cluster hw hs.real ht.real z)
    (L.cluster hw hs.imag ht.imag z)) (add_le_add (L.cluster hw hs.real ht.imag z)
    (L.cluster hw hs.imag ht.real z))).trans_eq ?_
  unfold costℂ
  ring

end YangMills.OS.SpatialGraph.Thermo
