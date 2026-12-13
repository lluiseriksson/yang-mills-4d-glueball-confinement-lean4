import YangMills.OS.WilsonThermoLimit

/-!
# The physical half-space tests

At time zero impose Gauss invariance, including the left action on the
first outgoing temporal links. All delayed tests are in this subspace.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided WilsonCylinder
open scoped Fin.CommRing
set_option synthInstance.maxSize 4096
variable {k N : ℕ} [NeZero k] [NeZero N]

abbrev Tail (k : ℕ) := ℕ → TimeLinks k × Space k

def act (b : TimeLinks k) (x : Space k) : Space k := fun e =>
  b e.1 * x e * (b (e.1 + Pi.single e.2 1))⁻¹

def physical (k : ℕ) : Submodule ℝ (Test k) where
  carrier := {f | ∀ b x a y u, f (act b x,prepend (b*a,y) u) = f (x,prepend (a,y) u)}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := fun {_ _} hf hg b x a y u => congrArg₂ (· + ·) (hf b x a y u) (hg b x a y u)
  smul_mem' := fun c _ hf b x a y u => congrArg (c • ·) (hf b x a y u)

omit [NeZero k] in
theorem physical_one : (1 : Test k) ∈ physical k := fun _ _ _ _ _ => rfl

omit [NeZero k] in
theorem physical_later (f : Test k) : later f ∈ physical k := fun _ _ _ _ _ => rfl

omit [NeZero k] in
theorem physical_shift (d : Lattice 3) {f : Test k} (h : f ∈ physical k) :
    shiftTest d f ∈ physical k := by
  let s (x : Space k) : Space k := fun e => x (e.1+d,e.2)
  let t (a : TimeLinks k) : TimeLinks k := fun v => a (v+d)
  intro b x a y u
  have he : s (act b x) = act (t b) (s x) := by
    funext e
    simp [act,s,t,add_right_comm e.1 d]
  have hu (z : TimeLinks k) : (fun n => (t (prepend (z,y) u n).1,s (prepend (z,y) u n).2)) =
      prepend (t z,s y) (fun n => (t (u n).1,s (u n).2)) := by funext n; cases n <;> rfl
  change f (s (act b x),fun n => (t (prepend (b*a,y) u n).1,s (prepend (b*a,y) u n).2)) =
    f (s x,fun n => (t (prepend (a,y) u n).1,s (prepend (a,y) u n).2))
  rw [he,hu,hu]
  exact h (t b) _ (t a) _ _

omit [NeZero k] in
theorem reduce_shift (x : Lattice 3) (i : Fin 3) :
    reduceSite N (x + Pi.single i 1) = (reduceSite N x).shift i := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [reduceSite,Pi.add_apply,Pi.single_eq_same,Int.cast_add,Int.cast_one]
    apply Fin.ext
    simp only [FinBox.shift, if_true, Fin.val_add]
    simp [reduceSite,Nat.add_mod_mod]
  · simp [reduceSite,FinBox.shift,h]

def onRay (N : ℕ) [NeZero N] (f : Test k) : C((torus 3 N).Rays k,ℝ) :=
  ⟨fun p => f (periodicHalf p),by fun_prop⟩

def onSlice (N : ℕ) [NeZero N] (f : C(Space k,ℝ)) : C((torus 3 N).Links k,ℝ) :=
  ⟨fun x => f (fun e => x (reduceEdge N e)),by fun_prop⟩

def onTail (N : ℕ) [NeZero N] (g : C(Tail k,ℝ)) : C((torus 3 N).Tails k,ℝ) :=
  ⟨fun u => g (periodicHalf (1,u)).2,by fun_prop⟩

def coord (p : (Lattice 3 × Fin 3) × Coord k) : C(Space k,ℝ) :=
  ⟨fun x => entry p.2 (x p.1),by fun_prop⟩

def product (u : C(Space k,ℝ)) (g : C(Tail k,ℝ)) : Test k :=
  ⟨fun p => u p.1 * g p.2,by fun_prop⟩

def products (k : ℕ) [NeZero k] : Set (Test k) :=
  {f | ∃ u ∈ Submonoid.closure (Set.range coord), ∃ g, f = product u g}

theorem products_dense :
    Dense (Submodule.span ℝ (products k) : Set (Test k)) := by
  have h : (Algebra.adjoin ℝ (products k)).SeparatesPoints := by
    intro x y hxy
    by_contra hn
    have e (u : C(Space k,ℝ)) (hu : u ∈ Submonoid.closure (Set.range coord)) (g : C(Tail k,ℝ)) :
        u x.1 * g x.2 = u y.1 * g y.2 := by
      by_contra ne
      exact hn ⟨_,⟨product u g,Algebra.subset_adjoin ⟨u,hu,g,rfl⟩,rfl⟩,ne⟩
    apply hxy
    apply Prod.ext
    · have h (p) : coord p x.1 = coord p y.1 := by
        simpa using e (coord p) (Submonoid.subset_closure (Set.mem_range_self _)) 1
      funext l
      apply Subtype.ext
      ext i j
      apply Complex.ext
      · exact h (l,i,j,true)
      · exact h (l,i,j,false)
    · by_contra ne
      obtain ⟨g,hg,hg',_⟩ := exists_continuous_zero_one_of_isClosed
        isClosed_singleton isClosed_singleton (show Disjoint ({x.2} : Set _) {y.2} by simpa using ne)
      have H := e 1 (Submonoid.one_mem _) g
      simp [hg (Set.mem_singleton _),hg' (Set.mem_singleton _)] at H
  have hh : (↑(Submonoid.closure (products k)) : Set (Test k)) ⊆ Submodule.span ℝ (products k) := by
    intro f hf
    apply Submodule.subset_span
    induction hf using Submonoid.closure_induction_left with
    | one => exact ⟨1,Submonoid.one_mem _,1,by ext; simp [product]⟩
    | mul_left x hx y _ ih =>
      obtain ⟨u,hu,g,rfl⟩ := hx
      obtain ⟨v,hv,w,rfl⟩ := ih
      exact ⟨u*v,Submonoid.mul_mem _ hu hv,g*w,ContinuousMap.ext fun _ => mul_mul_mul_comm _ _ _ _⟩
  intro f
  have hd : f ∈ (Algebra.adjoin ℝ (products k)).topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ h]
    exact Algebra.mem_top
  change f ∈ closure (↑(Algebra.adjoin ℝ (products k)).toSubmodule : Set (Test k)) at hd
  rw [Algebra.adjoin_eq_span] at hd
  exact closure_mono (Submodule.span_le.mpr hh) hd


end YangMills.OS.SpatialGraph.Thermo
