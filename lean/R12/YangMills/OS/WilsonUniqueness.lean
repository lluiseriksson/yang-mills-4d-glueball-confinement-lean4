import YangMills.OS.WilsonLocalUniqueness
import YangMills.OS.WilsonLocalLaw

/-! # Uniqueness and convergence of the whole sequence of periodic laws -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ ψ : ℕ → ℕ} {μ ν : ProbabilityMeasure (Config k)}

theorem Limit.unique (L : Limit hb φ μ) (M : Limit hb ψ ν)
    (hw : β ≤ Real.log (393/392) / 4) : μ = ν :=
  L.localLaw.unique M.localLaw hb hw

/-- All indices, with the original side convention N = i+2. -/
theorem Limit.full (L : Limit hb φ μ) (hk : 2 ≤ k) (hw : β ≤ Real.log (393/392) / 4) :
    Limit hb id μ := by
  refine ⟨strictMono_id,?_,L.spatial,L.massive,L.variance⟩
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨j,_,hj⟩ := strictMono_subseq_of_tendsto_atTop hn
  obtain ⟨ρ,l,hl,hρ⟩ := CompactSpace.tendsto_subseq
    (fun i => volume k hb.le (ns (j i)+2))
  have M : Limit hb ((ns ∘ j) ∘ l) ρ := limit_of_tendsto hk hw (hj.comp hl) hρ
  exact ⟨j ∘ l, (M.unique L hw) ▸ M.weak⟩

theorem Limit.full_sequence (L : Limit hb φ μ) (hk : 2 ≤ k) (hw : β ≤ Real.log (393/392) / 4)
    (F : Config k → ℝ) (hf : Continuous F) :
    Tendsto (fun i => expect (volume k hb.le (i+2)) F) atTop (𝓝 (expect μ F)) :=
  (L.full hk hw).correlation F hf

end YangMills.OS.SpatialGraph.Thermo
