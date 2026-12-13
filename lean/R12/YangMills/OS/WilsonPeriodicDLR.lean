import YangMills.OS.WilsonStrongLimit
import YangMills.OS.WilsonDLRPlaquette

/-!
# Identification with the stationary, spatially periodic Wilson limit

For a finite spatial period we condition on the exterior in an embedded
box. Conditioning on every periodic image in the full covering space
would reveal the very links we want to resample.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

namespace Thermo

variable {N k r : ℕ} [NeZero N] [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

theorem volume_conditional (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (hN : 2*(r+2) < N) {R : Finset Point} (hr : ∀ z ∈ R, length₁ z ≤ r)
    {F : Config k → ℝ} (hf : Continuous F) :
    let ν := (volume k hb.le N).map (continuous_truncate (r+2)).measurable.aemeasurable
    resample R β F =ᵐ[(ν : Measure _)] (ν : Measure _)[F | outside R k] := by
  intro ν
  have h : LawOn β ν R := fun z hz => volume_ball hk hb hw hN z (hr z hz)
  exact h.conditional hf

/-- Applies also to the earlier subsequential witnesses. -/
theorem Limit.dlr (L : Limit hb φ μ) : DLR β μ := L.localLaw.dlr

theorem Limit.conditional (L : Limit hb φ μ) (R : Finset Point)
    {F : Config k → ℝ} (hf : Continuous F) :
    resample R β F =ᵐ[(μ : Measure _)] (μ : Measure _)[F | outside R k] :=
  L.dlr R F hf

end Thermo

open Thermo

/-- One law for the full periodic sequence, the DLR equations and
arbitrary prescribed exteriors along any exhaustion. -/
theorem sun_3d_dlr {k : ℕ} [NeZero k] {β : ℝ} (hk : 2 ≤ k)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    ∃ μ : ProbabilityMeasure (Config k), Limit hb id μ ∧ DLR β μ ∧
      (∀ ν, DLR β ν ↔ ν = μ) ∧
      (∀ R : ℕ → Finset Point, Exhausts R → ∀ w : ℕ → Config k,
        Tendsto (fun i => gibbs (R i) β (w i)) atTop (𝓝 μ)) ∧
      (∀ (R : Finset Point) (F : Config k → ℂ), Integrable F (μ : Measure _) →
        (fun w => meanℂ (gibbs R β w) F) =ᵐ[(μ : Measure _)] (μ : Measure _)[F | outside R k]) ∧
      0 < connected μ (probe k) 0 ∧
      (∀ c : ℂ, 0 < expect μ (fun w => ‖wilsonWord k mixedSquare w - c‖ ^ 2)) ∧
      (0 < lengthBound β ∧ lengthBound β ≤ 2 / Real.log (5/2)) ∧
      ∀ p q (a : Lattice 3),
        ‖covarianceℂ μ (wilsonWord k p) (wilsonWord k q) (a,0)‖ ≤
          prefactor β (footprint p) (footprint q) (wilsonWord k p) (wilsonWord k q) *
            Real.exp (-((∑ i, (a i).natAbs : ℕ) : ℝ) / lengthBound β) := by
  obtain ⟨_,μ,L,hu,_⟩ := sun_3d_unique_clustering hk hb hw
  obtain ⟨ν,h,hu',hv,hc,hp,hl,hr⟩ := sun_3d_gibbs hk hb hw
  have he : ν = μ := (hu ν).mp h.localLaw
  subst ν
  exact ⟨μ,L,h,hu',hv,hc,L.nontrivial,hp,hl,hr⟩

end YangMills.OS.SpatialGraph
