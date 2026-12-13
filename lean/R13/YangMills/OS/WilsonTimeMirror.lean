import YangMills.OS.WilsonPeriodicDLR

/-!
# From the symmetric OS pairing to time reversal of the entire law

Products of past and future tests form a multiplicative family separating
configurations. Stone-Weierstrass promotes the pairing identity at zero
separation to equality of Borel probabilities.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

theorem separating_dense {X : Type} [TopologicalSpace X] [CompactSpace X]
    (s : Set C(X,ℝ)) (one : 1 ∈ s) (mul : ∀ f ∈ s, ∀ g ∈ s, f*g ∈ s)
    (sep : ∀ x y : X, (∀ f ∈ s, f x = f y) → x = y) :
    Dense (Submodule.span ℝ s : Set C(X,ℝ)) := by
  have h : (Algebra.adjoin ℝ s).SeparatesPoints := by
    intro x y hxy
    by_contra hn
    apply hxy
    exact sep x y fun f hf => by
      by_contra ne
      exact hn ⟨_,⟨f,Algebra.subset_adjoin hf,rfl⟩,ne⟩
  have hh : (↑(Submonoid.closure s) : Set C(X,ℝ)) ⊆ Submodule.span ℝ s := by
    intro f hf
    apply Submodule.subset_span
    induction hf using Submonoid.closure_induction_left with
    | one => exact one
    | mul_left x hx y _ ih => exact mul _ hx _ ih
  intro f
  have hd : f ∈ (Algebra.adjoin ℝ s).topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ h]
    exact Algebra.mem_top
  change f ∈ closure (↑(Algebra.adjoin ℝ s).toSubmodule : Set C(X,ℝ)) at hd
  rw [Algebra.adjoin_eq_span] at hd
  exact closure_mono (Submodule.span_le.mpr hh) hd

theorem tests_ext {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {x y : X} (h : ∀ f : C(X,ℝ), f x = f y) : x = y := by
  by_contra ne
  obtain ⟨f,hf,hg,_⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (show Disjoint ({x} : Set _) {y} by simpa using ne)
  exact zero_ne_one ((hf (Set.mem_singleton _)).symm.trans ((h f).trans (hg (Set.mem_singleton _))))

variable {k : ℕ} [NeZero k]

def timeMirror (w : Config k) : Config k :=
  (fun t => w.1 (-t),fun t => (w.2 (-t-1))⁻¹)

@[fun_prop] theorem continuous_timeMirror : Continuous (timeMirror (k := k)) := by
  unfold timeMirror
  fun_prop

omit [NeZero k] in
theorem future_timeMirror (w : Config k) : future (timeMirror w) = past w := by
  simp [future,timeMirror,past,neg_add_rev,sub_eq_add_neg,add_comm]

omit [NeZero k] in
theorem past_timeMirror (w : Config k) : past (timeMirror w) = future w := by
  simp [past,timeMirror,future]

private def pairTest (f g : Test k) : C(Config k,ℝ) :=
  ⟨fun w => f (past w) * g (future w), by fun_prop⟩

private theorem pair_dense :
    Dense (Submodule.span ℝ {F : C(Config k,ℝ) | ∃ f g, F = pairTest f g} : Set C(Config k,ℝ)) := by
  apply separating_dense
  · exact ⟨1,1,ContinuousMap.ext fun _ => (one_mul _).symm⟩
  · rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    exact ⟨a*c,b*d,ContinuousMap.ext fun _ => mul_mul_mul_comm _ _ _ _⟩
  intro w v h
  have hp : past w = past v := tests_ext fun f => by
    simpa [pairTest] using h _ ⟨f,1,rfl⟩
  have hf : future w = future v := tests_ext fun g => by
    simpa [pairTest] using h _ ⟨1,g,rfl⟩
  have e (x : Config k) : glue (future x).1 (past x).2 (future x).2 = x := by
    apply Prod.ext
    · funext t
      cases t with
      | ofNat i => cases i <;> rfl
      | negSucc i => rfl
    · funext t
      cases t with
      | ofNat i => rfl
      | negSucc i => exact inv_inv _
  exact (e w).symm.trans (by rw [hp,hf,e])

variable {μ : ProbabilityMeasure (Config k)}

omit [NeZero k] in
theorem preserving_of_tests {T : Config k → Config k} (ht : Continuous T)
    (h : ∀ F : C(Config k,ℝ), expect μ (fun w => F (T w)) = expect μ F) :
    MeasurePreserving T (μ : Measure (Config k)) (μ : Measure (Config k)) := by
  refine ⟨ht.measurable,?_⟩
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map ht.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  exact h ⟨F,F.continuous⟩

theorem timeMirror_preserving (h : Massive μ) :
    MeasurePreserving timeMirror (μ : Measure (Config k)) (μ : Measure (Config k)) := by
  let E (T : Config k → Config k) (ht : Continuous T) : C(Config k,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => expect μ (fun w => F (T w))
      map_add' := fun F G => integral_add (Slice.test_integrable (F.continuous.comp ht))
        (Slice.test_integrable (G.continuous.comp ht))
      map_smul' := fun c F => integral_const_mul c _ }
  have hc (T) (ht : Continuous T) : Continuous (E T ht) := by
    change Continuous (fun F : C(Config k,ℝ) => ∫ w, F (T w) ∂(μ : Measure (Config k)))
    exact continuous_average (μ : Measure (Config k)) (f := fun (F : C(Config k,ℝ)) w => F (T w)) (by fun_prop)
  apply preserving_of_tests continuous_timeMirror
  intro F
  refine (isClosed_eq (hc timeMirror continuous_timeMirror) (hc id continuous_id)).closure_subset_iff.mpr
    ?_ (pair_dense F)
  intro G hg
  change E timeMirror continuous_timeMirror G = E id continuous_id G
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,g,rfl⟩ := hx
    change expect μ (fun w => f (past (timeMirror w)) * g (future (timeMirror w))) =
      expect μ (fun w => f (past w) * g (future w))
    simp only [past_timeMirror,future_timeMirror,mul_comm (f (future _))]
    exact h.symm g f
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,map_add,hx,hy]
  | smul a x _ hx =>
    rw [map_smul,map_smul,hx]

end YangMills.OS.SpatialGraph.Thermo
