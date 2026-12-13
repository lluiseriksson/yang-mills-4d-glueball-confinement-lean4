import YangMills.OS.WilsonStationary

/-!
# All integer times at a fixed spatial volume

Compactness provides a probability on two-sided link paths. Its exact window
marginals identify it with the stationary Wilson chain. In particular every
fixed offset of either time boundary gives the same weak limit.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

namespace TwoSided

variable {X A : Type} [One X] [Group A]

def trim (m : ℕ) (u : ℕ → A × X) : ℕ → A × X :=
  pad (fun i : Fin m => u i)

def crop (l r : ℕ) (w : World X A) : World X A :=
  glue (w.1 0) (trim l (past w).2) (trim r (future w).2)

theorem trim_eq {m : ℕ} {u v : ℕ → A × X} (h : ∀ i < m, u i = v i) :
    trim m u = trim m v :=
  congrArg pad (funext fun i : Fin m => h i i.isLt)

theorem trim_pad {m : ℕ} (u : Fin m → A × X) : trim m (pad u) = pad u := by
  apply congrArg pad
  funext i
  simp [pad]

variable [TopologicalSpace X] [TopologicalSpace A] [ContinuousInv A]

@[fun_prop] theorem continuous_crop (l r : ℕ) :
    Continuous (crop (X := X) (A := A) l r) := by
  unfold crop trim
  apply continuous_glue <;> fun_prop

omit [ContinuousInv A] in
theorem crop_tendsto (a b : ℕ) (w : World X A) :
    Tendsto (fun m : ℕ => crop (m+a) (m+b) w) atTop (𝓝 w) := by
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    cases i with
    | ofNat i =>
      cases i with
      | zero => exact Eventually.of_forall fun _ => rfl
      | succ i =>
        filter_upwards [eventually_gt_atTop i] with m hm
        rw [trim,pad,dif_pos (show i < m+b by omega)]
        rfl
    | negSucc i =>
      filter_upwards [eventually_gt_atTop i] with m hm
      rw [trim,pad,dif_pos (show i < m+a by omega)]
      rfl
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    cases i with
    | ofNat i =>
      filter_upwards [eventually_gt_atTop i] with m hm
      rw [trim,pad,dif_pos (show i < m+b by omega)]
      rfl
    | negSucc i =>
      filter_upwards [eventually_gt_atTop i] with m hm
      rw [trim,pad,dif_pos (show i < m+a by omega)]
      exact (inv_inv _).symm

end TwoSided

namespace TwoSided
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem expect_map (μ : ProbabilityMeasure X) {Y : Type} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {g : X → Y} (hg : Continuous g)
    {F : Y → ℝ} (hf : Continuous F) :
    expect (μ.map hg.measurable.aemeasurable) F = expect μ (fun x => F (g x)) :=
  integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable

end TwoSided

namespace SpatialGraph
variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} (hb : 0 ≤ β)

theorem cut_rays (l r : ℕ) (F : G.Paths k → ℝ) :
    G.cut hb l r F = ∫ x, G.rayIntegral hb l x (fun u =>
      G.rayIntegral hb r x (fun v => F (glue x u v))) ∂G.μ k := by
  simp only [cut,rayIntegral,mul_assoc,integral_const_mul]

theorem cut_crop {l r m : ℕ} (hl : l ≤ m) (hr : r ≤ m) (F : G.Paths k → ℝ)
    (hf : Continuous F) :
    G.cut hb m m (fun w => F (crop l r w)) = G.cut hb l r F := by
  rw [G.cut_rays,G.cut_rays]
  apply integral_congr_ae
  filter_upwards [] with x
  let f (u v : G.Tails k) := F (glue x (trim l u) (trim r v))
  have he (u v : G.Tails k) : F (crop l r (glue x u v)) = f u v := by
    rw [crop,past_glue,future_glue]
    rfl
  simp_rw [he]
  have hc : Continuous (fun p : G.Tails k × G.Tails k => f p.1 p.2) := by
    unfold f trim
    apply hf.comp
    apply continuous_glue <;> fun_prop
  have e (u : G.Tails k) : G.rayIntegral hb m x (f u) = G.rayIntegral hb r x (f u) := by
    refine G.ray_restrict hb hr x _ (hc.comp (continuous_const.prodMk continuous_id)) ?_
    intro v w h
    unfold f
    rw [trim_eq h]
  simp_rw [e]
  have ha : Continuous (fun u => G.rayIntegral hb r x (f u)) := by
    apply continuous_average _ (f := fun u v => G.weight hb r (x,v) * f u (pad v))
    exact (((G.continuous_weight hb r).comp (continuous_const.prodMk continuous_snd))).mul
      (hc.comp (continuous_fst.prodMk ((continuous_pad _).comp continuous_snd)))
  rw [G.ray_restrict hb hl x _ ha (by intro u v h; unfold f; rw [trim_eq h])]
  simp only [rayIntegral,f,trim_pad]

def slab (k : ℕ) [NeZero k] (m : ℕ) : ProbabilityMeasure (G.Paths k) :=
  ProbabilityMeasure.map (⟨G.pathGibbs k hb (m+m),inferInstance⟩ : ProbabilityMeasure (G.History k (m+m)))
    (show Continuous (fun p => move (m : ℤ) (G.forward (m+m) (k := k) p)) by fun_prop).measurable.aemeasurable

theorem slab_expect (m : ℕ) {F : G.Paths k → ℝ} (hf : Continuous F) :
    expect (G.slab hb k m) F = G.cut hb m m F := by
  rw [G.cut_path hb m m F hf]
  exact integral_map (show Continuous (fun p => move (m : ℤ) (G.forward (m+m) (k := k) p))
    by fun_prop).measurable.aemeasurable hf.aestronglyMeasurable

def Stationary (μ : ProbabilityMeasure (G.Paths k)) : Prop :=
  ∀ (l r : ℕ) (F : G.Paths k → ℝ), Continuous F →
    expect μ (fun w => F (crop l r w)) = G.cut hb l r F

theorem stationary_exists (k : ℕ) [NeZero k] :
    ∃ μ : ProbabilityMeasure (G.Paths k), G.Stationary hb μ := by
  obtain ⟨μ,φ,hφ,h⟩ := CompactSpace.tendsto_subseq (G.slab hb k)
  refine ⟨μ,fun l r F hf => ?_⟩
  have hc := show Continuous (fun w => F (crop l r w)) from hf.comp (continuous_crop l r)
  apply tendsto_nhds_unique (weak_expect h hc)
  apply tendsto_const_nhds.congr'
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop l),
    hφ.tendsto_atTop.eventually (eventually_ge_atTop r)] with i hi hj
  exact ((G.slab_expect hb (φ i) hc).trans (G.cut_crop hb hi hj F hf)).symm

variable {G hb} {μ : ProbabilityMeasure (G.Paths k)}

theorem Stationary.windows (h : G.Stationary hb μ) (a b : ℕ)
    {F : G.Paths k → ℝ} (hf : Continuous F) :
    Tendsto (fun m => G.cut hb (m+a) (m+b) F) atTop (𝓝 (expect μ F)) := by
  simp_rw [← h _ _ F hf]
  let g : C(G.Paths k, ℝ) := ⟨F,hf⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
  · intro m
    exact (hf.comp (continuous_crop _ _)).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    exact Filter.Eventually.of_forall fun x => g.norm_coe_le_norm _
  · exact Filter.Eventually.of_forall fun x => hf.continuousAt.tendsto.comp (crop_tendsto a b x)

theorem Stationary.time (h : G.Stationary hb μ) {F : G.Paths k → ℝ} (hf : Continuous F) :
    expect μ (fun w => F (move 1 w)) = expect μ F := by
  have ht := h.windows 0 1 (show Continuous (fun w => F (move 1 w)) from hf.comp (continuous_move 1))
  simp_rw [Nat.add_zero,G.cut_move hb _ _ F hf] at ht
  exact tendsto_nhds_unique ht (h.windows 1 0 hf)

end SpatialGraph
end YangMills.OS
