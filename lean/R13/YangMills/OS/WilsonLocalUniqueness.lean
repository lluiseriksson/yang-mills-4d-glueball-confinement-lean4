import YangMills.OS.WilsonBoundaryDecay

/-! # Uniqueness for the infinite lattice local equations -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {β : ℝ} {μ ν : ProbabilityMeasure (Config k)}

def truncate (m : ℕ) (w : Config k) : Config k :=
  assemble fun z => if z ∈ box m then read w z else 1

omit [NeZero k] in
@[fun_prop] theorem continuous_truncate (m : ℕ) :
    Continuous (truncate (k := k) m) := by
  apply continuous_assemble.comp
  apply continuous_pi
  intro z
  by_cases h : z ∈ box m <;> simp only [h,↓reduceIte] <;> fun_prop

omit [NeZero k] in
theorem truncate_local (m : ℕ) (F : Config k → ℝ) :
    OnSites (box m) (fun w => F (truncate m w)) := by
  intro w v h
  apply congrArg F
  apply read_ext
  intro z
  by_cases hz : z ∈ box m
  · exact (if_pos hz).trans ((h z hz).trans (if_pos hz).symm)
  · simp [truncate,hz]

omit [NeZero k] in
theorem truncate_tendsto (w : Config k) :
    Tendsto (fun m => truncate m w) atTop (𝓝 w) := by
  have he (z : Point) : ∀ᶠ m in atTop, read w z = read (truncate m w) z :=
    (eventually_ge_atTop (length₁ z)).mono fun _ hm => (if_pos (mem_box hm)).symm
  exact (continuous_assemble.tendsto (read w)).comp
    (tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr' (he z))

theorem expect_truncate (μ : ProbabilityMeasure (Config k)) (F : C(Config k,ℝ)) :
    Tendsto (fun m => expect μ (fun w => F (truncate m w))) atTop (𝓝 (expect μ F)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · intro m
    exact (F.continuous.comp (continuous_truncate m)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Filter.Eventually.of_forall fun _ => F.norm_coe_le_norm _
  · exact Filter.Eventually.of_forall fun w => (F.continuous.tendsto w).comp (truncate_tendsto w)

/-- Even without assuming translation invariance, the local Wilson
identity determines at most one probability law at these couplings. -/
theorem LocalLaw.unique (h : LocalLaw β μ) (g : LocalLaw β ν)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) : μ = ν := by
  apply Subtype.ext
  change (μ : Measure (Config k)) = (ν : Measure (Config k))
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let f : C(Config k,ℝ) := ⟨F,F.continuous⟩
  apply tendsto_nhds_unique (expect_truncate μ f)
  refine (expect_truncate ν f).congr' (Filter.Eventually.of_forall fun m => ?_)
  exact g.same_local h hb hw (F := ⟨fun w => f (truncate m w), by fun_prop⟩)
    (truncate_local _ _)

end YangMills.OS.SpatialGraph.Thermo
