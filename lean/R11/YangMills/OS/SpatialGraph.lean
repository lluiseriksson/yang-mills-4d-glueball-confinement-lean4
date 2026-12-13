import YangMills.OS.WilsonSlab

/-!
# Finite spatial graphs, oriented Wilson loops and vertex gauges

An edge carries one independent link. A false flag traverses it backwards.
A face is any closed word, with multiplicities allowed. An edge on a cycle
admits a return walk avoiding that edge, independently of the face list.
-/

noncomputable section
namespace YangMills.OS

def IsWalk {V E : Type} (src dst : E → V) : V → List (E × Bool) → V → Prop
  | u, [], v => u = v
  | u, (e,true) :: w, v => u = src e ∧ IsWalk src dst (dst e) w v
  | u, (e,false) :: w, v => u = dst e ∧ IsWalk src dst (src e) w v

structure SpatialGraph where
  V : Type
  E : Type
  F : Type
  [vertices : Fintype V]
  [edges : Fintype E]
  [faces : Fintype F]
  src : E → V
  dst : E → V
  base : F → V
  word : F → List (E × Bool)
  closed : ∀ p, IsWalk src dst (base p) (word p) (base p)

namespace SpatialGraph
attribute [instance] vertices edges faces
open MeasureTheory WilsonCylinder

variable (G : SpatialGraph) {k : ℕ}

abbrev Links (k : ℕ) := G.E → Color k
abbrev Frame (k : ℕ) := G.V → Color k
abbrev Walk := IsWalk G.src G.dst

def Connected : Prop := ∀ u v, ∃ w, G.Walk u w v

def HasCycle : Prop :=
  ∃ (e : G.E) (w : List (G.E × Bool)), G.Walk (G.dst e) w (G.src e) ∧ e ∉ w.map Prod.fst

/-- Sufficient for variation of the *sum* of face traces, even with arbitrary
overlap. The first edge of this face is traversed just once. -/
def HasFaceWitness : Prop :=
  ∃ (p : G.F) (e : G.E) (w : List (G.E × Bool)),
    G.word p = (e,true) :: w ∧ e ∉ w.map Prod.fst

theorem cycle_of_face (h : G.HasFaceWitness) : G.HasCycle := by
  obtain ⟨p,e,w,hw,he⟩ := h
  have hc := G.closed p
  rw [hw, IsWalk] at hc
  exact ⟨e,w,hc.1 ▸ hc.2,he⟩

def gauge (a : G.Frame k) (x : G.Links k) : G.Links k :=
  fun i => a (G.src i) * x i * (a (G.dst i))⁻¹

def hol (x : G.Links k) : List (G.E × Bool) → Color k
  | [] => 1
  | (e,true) :: w => x e * hol x w
  | (e,false) :: w => (x e)⁻¹ * hol x w

theorem hol_continuous [NeZero k] (w : List (G.E × Bool)) :
    Continuous (fun x : G.Links k => G.hol x w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    rcases i with ⟨e,_|_⟩
    · exact (continuous_apply e).inv.mul ih
    · exact (continuous_apply e).mul ih

theorem hol_gauge (a : G.Frame k) (x : G.Links k) {u v : G.V} {w : List (G.E × Bool)}
    (hw : G.Walk u w v) :
    G.hol (G.gauge a x) w = a u * G.hol x w * (a v)⁻¹ := by
  induction w generalizing u with
  | nil =>
    change u = v at hw
    simp [hol, hw]
  | cons i w ih =>
    rcases i with ⟨e,_|_⟩ <;> rw [Walk, IsWalk] at hw <;>
      rw [hol, hol, ih hw.2, hw.1] <;> unfold gauge <;> group

theorem hol_trivial (x : G.Links k) (w : List (G.E × Bool))
    (h : ∀ e ∈ w.map Prod.fst, x e = 1) : G.hol x w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases i with ⟨e,_|_⟩ <;> simp only [List.map_cons, List.forall_mem_cons] at h <;>
      simp [hol, h.1, ih h.2]

def invariant (k : ℕ) : Submodule ℝ C(G.Links k, ℝ) where
  carrier := {f | ∀ a x, f (G.gauge a x) = f x}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg a x => congrArg₂ (· + ·) (hf a x) (hg a x)
  smul_mem' := fun c _ hf a x => congrArg (c • ·) (hf a x)

theorem invariant_closed (k : ℕ) :
    IsClosed (G.invariant k : Set C(G.Links k, ℝ)) := by
  change IsClosed {f : C(G.Links k, ℝ) | ∀ a x, f (G.gauge a x) = f x}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun x =>
    isClosed_eq (continuous_eval_const _) (continuous_eval_const _)

theorem invariant_one (k : ℕ) : (1 : C(G.Links k, ℝ)) ∈ G.invariant k := fun _ _ => rfl

theorem walk_append {u v z : G.V} {w t : List (G.E × Bool)}
    (hw : G.Walk u w v) (ht : G.Walk v t z) : G.Walk u (w ++ t) z := by
  induction w generalizing u with
  | nil =>
    change u = v at hw
    exact hw.symm ▸ ht
  | cons i w ih =>
    rcases i with ⟨e,_|_⟩ <;> rw [Walk, IsWalk] at hw <;>
      rw [List.cons_append, Walk, IsWalk] <;> exact ⟨hw.1,ih hw.2⟩

/-- In a forest every edge is a cut. After fixing some links to one,
a constant gauge on the component beyond the next cut preserves them. -/
theorem gauge_trivial (h : ¬ G.HasCycle) (x : G.Links k) : ∃ a, G.gauge a x = 1 := by
  classical
  have aux (s : Finset G.E) : ∃ a, ∀ e ∈ s, G.gauge a x e = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert e s he ih =>
      obtain ⟨a,ha⟩ := ih
      let reach (v : G.V) := ∃ w, G.Walk (G.dst e) w v ∧ e ∉ w.map Prod.fst
      have hd : reach (G.dst e) := ⟨[],rfl,by simp⟩
      have hs : ¬ reach (G.src e) := fun hr => h ⟨e,hr⟩
      let b : G.Frame k := fun v => if reach v then G.gauge a x e else 1
      have same (f : G.E) (hf : f ∈ s) : b (G.src f) = b (G.dst f) := by
        have hn : e ≠ f := fun eq => he (eq ▸ hf)
        have iff : reach (G.src f) ↔ reach (G.dst f) := by
          constructor
          · rintro ⟨w,hw,he'⟩
            exact ⟨w ++ [(f,true)],G.walk_append hw ⟨rfl,rfl⟩,by simp [he',hn]⟩
          · rintro ⟨w,hw,he'⟩
            exact ⟨w ++ [(f,false)],G.walk_append hw ⟨rfl,rfl⟩,by simp [he',hn]⟩
        simp only [b, iff]
      refine ⟨b*a, fun f hf => ?_⟩
      have hg : G.gauge (b*a) x f = b (G.src f) * G.gauge a x f * (b (G.dst f))⁻¹ := by
        simp [gauge,mul_assoc]
      rw [hg]
      rcases Finset.mem_insert.mp hf with rfl | hf
      · simp [b, hs, hd]
      · simp [same f hf, ha f hf]
  obtain ⟨a,ha⟩ := aux Finset.univ
  exact ⟨a,funext fun e => ha e (Finset.mem_univ e)⟩

variable [NeZero k]

def loopTrace (k : ℕ) [NeZero k] (w : List (G.E × Bool)) : C(G.Links k, ℝ) :=
  ⟨fun x => traceProbe k (G.hol x w), (traceProbe_continuous k).comp (G.hol_continuous w)⟩

theorem loop_invariant {w : List (G.E × Bool)} {u : G.V} (hw : G.Walk u w u) :
    G.loopTrace k w ∈ G.invariant k := by
  intro a x
  simp only [loopTrace, ContinuousMap.coe_mk, G.hol_gauge a x hw]
  rw [mul_assoc, traceProbe_cyclic]
  simp

theorem loop_one (k : ℕ) [NeZero k] (w : List (G.E × Bool)) :
    G.loopTrace k w 1 = 1 := by
  change traceProbe k (G.hol 1 w) = _
  rw [G.hol_trivial _ _ (by intros; rfl)]
  unfold traceProbe fundamentalObservable
  rw [sunHaarProb_trace_re_nontrivial, div_self (by exact_mod_cast NeZero.ne k)]

theorem loop_lt (hk : 2 ≤ k) (e : G.E) {w : List (G.E × Bool)} (he : e ∉ w.map Prod.fst) :
    ∃ x, G.loopTrace k ((e,true) :: w) x < 1 := by
  classical
  by_contra! h
  have eq (g : Color k) : fundamentalObservable k g = k := by
    let x : G.Links k := fun f => if e = f then g else 1
    have hh : G.hol x w = 1 := G.hol_trivial x w fun f hf =>
      if_neg (fun eq : e = f => he (eq ▸ hf))
    have hx := h x
    simp only [loopTrace, ContinuousMap.coe_mk, hol, hh, mul_one, x, if_true] at hx
    have hn : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
    exact (div_eq_one_iff_eq hn.ne').mp (le_antisymm (le_of_abs_le (traceProbe_bound g)) hx)
  have hz := fundamentalObservable_mean_zero k hk
  simp_rw [eq] at hz
  exact (NeZero.ne k) (by simpa using hz)

end SpatialGraph
end YangMills.OS
