import YangMills.OS.OSSpatialMassGap

/-!
# Joint Euclidean clustering on the completed OS space

A dense family suffices for weak convergence of the integer translates.
To handle arbitrary nonnegative time, split off the fractional part and
use uniform convergence on its compact orbit.
-/

noncomputable section
namespace YangMills.OS.SpatialOSData

open Filter Topology
open scoped InnerProductSpace

variable {ι : Type} {l : Filter ι}

private theorem compact_limit {X : Type} [TopologicalSpace X] {F : ι → X → ℂ}
    (he : Equicontinuous F) {s : Set X} (hs : IsCompact s) {c : ℂ}
    (h : ∀ x ∈ s, Tendsto (fun i => F i x) l (𝓝 c)) {v : ι → X} (hv : ∀ i, v i ∈ s) :
    Tendsto (fun i => F i (v i)) l (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U (x : X) := {y | ∀ i, dist (F i x) (F i y) < ε/2}
  obtain ⟨t,ht,hu⟩ := hs.elim_nhds_subcover U
    fun x _ => Metric.equicontinuousAt_iff_right.mp (he x) _ (half_pos hε)
  filter_upwards [(eventually_all_finset t).mpr fun x hx =>
    Metric.tendsto_nhds.mp (h x (ht x hx)) _ (half_pos hε)] with i hi
  obtain ⟨x,hx,hxi⟩ := Set.mem_iUnion₂.mp (hu (hv i))
  refine lt_of_le_of_lt (dist_triangle_left _ _ (F i x)) ?_
  exact (add_lt_add (hxi i) (hi x hx)).trans_eq (add_halves ε)

variable {E : Type} [AddCommGroup E] [Module ℂ E] {d : ℕ} (S : SpatialOSData E d)

local notation "D" => S.toOSData
local notation "K" => OSHilbert S.B
local notation "Ω" => osVacuum S.toOSData

private theorem contract (p : Lattice d × NNReal) (x : K) :
    ‖S.euclidean p x‖ ≤ ‖x‖ := by
  change ‖S.V p.1 (osTransfer D p.2 x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact norm_osTransfer_apply_le D _ _

private theorem right_equicontinuous (p : ι → Lattice d × NNReal) (x : K) :
    Equicontinuous (fun i y => ⟪x,S.euclidean (p i) y⟫_ℂ) := by
  apply (LipschitzWith.uniformEquicontinuous _ ‖x‖₊ ?_).equicontinuous
  intro i
  refine lipschitzWith_iff_norm_sub_le.mpr fun y z => ?_
  rw [← inner_sub_right,← map_sub]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (S.contract _ _) (norm_nonneg _))

/-- Weak convergence to the vacuum projection extends by density in both slots. -/
theorem cluster_of_total (p : ι → Lattice d × NNReal) {J : Type} (j : J → K)
    (hd : Dense (Submodule.span ℂ (Set.range j) : Set K))
    (h : ∀ f g, Tendsto (fun i => ⟪j f,S.euclidean (p i) (j g)⟫_ℂ) l
      (𝓝 (⟪j f,Ω⟫_ℂ * ⟪Ω,j g⟫_ℂ))) (x y : K) :
    Tendsto (fun i => ⟪x,S.euclidean (p i) y⟫_ℂ) l (𝓝 (⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ)) := by
  have he : Equicontinuous (fun i u => ⟪u,S.euclidean (p i) y⟫_ℂ) := by
    apply (LipschitzWith.uniformEquicontinuous _ ‖y‖₊ ?_).equicontinuous
    intro i
    refine lipschitzWith_iff_norm_sub_le.mpr fun u v => ?_
    rw [← inner_sub_left,mul_comm (‖y‖₊ : ℝ)]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (S.contract _ _) (norm_nonneg _))
  refine (he.isClosed_setOf_tendsto (l := l) (f := fun u => ⟪u,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ)
    (by fun_prop)).closure_subset_iff.mpr ?_ (hd x)
  intro u hu
  refine ((S.right_equicontinuous p u).isClosed_setOf_tendsto (l := l)
    (f := fun v => ⟪u,Ω⟫_ℂ * ⟪Ω,v⟫_ℂ) (by fun_prop)).closure_subset_iff.mpr ?_ (hd y)
  intro v hv
  change Tendsto (fun i => ⟪u,S.euclidean (p i) v⟫_ℂ) l (𝓝 (⟪u,Ω⟫_ℂ * ⟪Ω,v⟫_ℂ))
  have base (f : J) : Tendsto (fun i => ⟪j f,S.euclidean (p i) v⟫_ℂ) l
      (𝓝 (⟪j f,Ω⟫_ℂ * ⟪Ω,v⟫_ℂ)) := by
    induction hv using Submodule.span_induction with
    | mem _ hv => obtain ⟨g,rfl⟩ := hv; exact h f g
    | zero => simp; exact tendsto_const_nhds
    | add a b _ _ ha hb => simpa only [map_add,inner_add_right,mul_add] using ha.add hb
    | smul c a _ ha =>
      simp only [map_smul,inner_smul_right,mul_left_comm ⟪j f,Ω⟫_ℂ c]
      exact ha.const_mul c
  induction hu using Submodule.span_induction with
  | mem _ hu => obtain ⟨f,rfl⟩ := hu; exact base f
  | zero => simp; exact tendsto_const_nhds
  | add a b _ _ ha hb => simpa only [inner_add_left,add_mul] using ha.add hb
  | smul c a _ ha =>
    simp only [inner_smul_left,mul_assoc]
    exact ha.const_mul _

/-- From integer time to continuous Euclidean time, along the same net. -/
theorem cluster_fractional (a : ι → Lattice d) (t : ι → NNReal)
    (h : ∀ x y : K, Tendsto (fun i => ⟪x,S.euclidean (a i,↑⌊t i⌋₊) y⟫_ℂ) l
      (𝓝 (⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ))) (x y : K) :
    Tendsto (fun i => ⟪x,S.euclidean (a i,t i) y⟫_ℂ) l
      (𝓝 (⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ)) := by
  let r (i : ι) := t i - ↑⌊t i⌋₊
  let s := (fun u : ℝ => osTransfer D u.toNNReal y) '' Set.Icc (0 : ℝ) 1
  have hs : IsCompact s := isCompact_Icc.image
    ((osTransfer_strong_continuous D y).comp continuous_real_toNNReal)
  have hv (i : ι) : osTransfer D (r i) y ∈ s := by
    refine ⟨↑(r i),⟨(r i).property,?_⟩,by simp⟩
    have hr : r i ≤ 1 := tsub_le_iff_right.mpr (by rw [add_comm]; exact (Nat.lt_floor_add_one (t i)).le)
    exact_mod_cast hr
  have e (i : ι) :
      S.euclidean (a i,t i) y = S.euclidean (a i,↑⌊t i⌋₊) (osTransfer D (r i) y) := by
    change S.V (a i) (osTransfer D (t i) y) =
      S.V (a i) (osTransfer D ↑⌊t i⌋₊ (osTransfer D (r i) y))
    rw [← osTransfer_add_apply,add_tsub_cancel_of_le (Nat.floor_le (zero_le (t i)))]
  simp_rw [e]
  refine compact_limit (S.right_equicontinuous (fun i => (a i,↑⌊t i⌋₊)) x) hs ?_ hv
  rintro _ ⟨u,_,rfl⟩
  simpa only [← osTransfer_inner_symm D u.toNNReal,osTransfer_vac] using h x (osTransfer D u.toNNReal y)

end YangMills.OS.SpatialOSData
