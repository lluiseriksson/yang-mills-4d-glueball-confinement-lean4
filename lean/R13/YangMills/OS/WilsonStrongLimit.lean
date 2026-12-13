import YangMills.OS.WilsonVolumeRate
import YangMills.OS.WilsonComplexDecay
import YangMills.OS.WilsonInfiniteOS

/-!
# The unique strong-coupling Wilson limit on ℤ³ × ℤ

The spatial index is the identity. The same limiting law controls all
continuous tests, ordinary spacetime correlations and the two physical
OS completions. All statements are at fixed lattice spacing.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

namespace Thermo

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

theorem Limit.volume_rate_complex (L : Limit hb φ μ) (hk : 2 ≤ k)
    (hw : β ≤ Real.log (393/392) / 4) {S : Finset Point} {F : C(Config k,ℂ)}
    (hs : OnSitesℂ S F) {n N : ℕ} [NeZero N] (hN : 2*(radius S + 2*n + 2) < N) :
    ‖meanℂ (volume k hb.le N) F - meanℂ μ F‖ ≤
      2 * (‖realPart F‖ + ‖imagPart F‖) * S.card * (1/2 : ℝ)^n := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,meanℂ_re _ F.continuous,meanℂ_re _ F.continuous,
    meanℂ_im _ F.continuous,meanℂ_im _ F.continuous]
  refine (add_le_add (L.volume_rate hk hw hs.real hN) (L.volume_rate hk hw hs.imag hN)).trans_eq ?_
  ring

theorem Limit.words (L : Limit hb φ μ) (hk : 2 ≤ k) (hw : β ≤ Real.log (393/392) / 4) :
    (∀ p, Tendsto (fun i => meanℂ (volume k hb.le (i+2)) (wilsonWord k p))
      atTop (𝓝 (meanℂ μ (wilsonWord k p)))) ∧
    ∀ p q z, ‖covarianceℂ μ (wilsonWord k p) (wilsonWord k q) z‖ ≤
      costℂ (footprint p) (wilsonWord k p) * costℂ (footprint q) (wilsonWord k q) *
        Real.exp (-mass₁ * length₁ z) :=
  ⟨fun p => L.full_complex hk hw _ (wilsonWord k p).continuous,
    fun p q z => L.cluster_complex hw (word_local k p) (word_local k q) z⟩

/-- One choice of constant per local observable works with all partners. -/
theorem Limit.clustering (L : Limit hb φ μ) (hw : β ≤ Real.log (393/392) / 4) :
    ∃ C : C(Config k,ℝ) → ℝ, (∀ F, 0 ≤ C F) ∧
      ∀ F G : C(Config k,ℝ), Local F → Local G → ∀ z : Point,
        |expect μ (fun w => F w * G (spacetimeShift z w)) - expect μ F * expect μ G| ≤
          C F * C G * Real.exp (-mass₁ * length₁ z) := by
  classical
  let support (F : C(Config k,ℝ)) := if h : Local F then Classical.choose h else ∅
  have hs (F : C(Config k,ℝ)) (h : Local F) : OnSites (support F) F := by
    rw [show support F = Classical.choose h from dif_pos h]
    exact Classical.choose_spec h
  exact ⟨fun F => cost (support F) ‖F‖,fun _ => cost_nonneg _ (norm_nonneg _),
    fun F G hf hg => L.cluster hw (hs F hf) (hs G hg)⟩

end Thermo

open Thermo

/-- Full weak convergence, uniqueness among all laws satisfying the
local identity, and simultaneous space and time clustering. -/
theorem sun_3d_unique_clustering {k : ℕ} [NeZero k] {β : ℝ}
    (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < mass₁ ∧ ∃ μ : ProbabilityMeasure (Config k),
      Limit hb id μ ∧ (∀ ν, LocalLaw β ν ↔ ν = μ) ∧
      (∀ F : Config k → ℝ, Continuous F →
        Tendsto (fun i => expect (volume k hb.le (i+2)) F) atTop (𝓝 (expect μ F))) ∧
      ∃ C : C(Config k,ℝ) → ℝ, (∀ F, 0 ≤ C F) ∧
        ∀ F G : C(Config k,ℝ), Local F → Local G → ∀ z : Point,
          |expect μ (fun w => F w * G (spacetimeShift z w)) - expect μ F * expect μ G| ≤
            C F * C G * Real.exp (-mass₁ * length₁ z) := by
  obtain ⟨_,φ,μ,L,_⟩ := sun_3d_thermo_limit hk hb hw
  refine ⟨mass₁_pos,μ,L.full hk hw,fun ν => ⟨fun h => h.unique L.localLaw hb hw,?_⟩,
    L.full_sequence hk hw,L.clustering hw⟩
  rintro rfl
  exact L.localLaw

theorem sun_3d_unique_os {k : ℕ} [NeZero k] {β : ℝ}
    (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    ∃ (μ : ProbabilityMeasure (Config k)) (L : Limit hb id μ),
      (∀ ν, LocalLaw β ν ↔ ν = μ) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), InfiniteOS A L := by
  obtain ⟨_,μ,L,hu,_⟩ := sun_3d_unique_clustering hk hb hw
  exact ⟨μ,L,hu,L.infiniteOS hk⟩

end YangMills.OS.SpatialGraph
