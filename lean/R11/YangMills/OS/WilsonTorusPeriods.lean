import YangMills.OS.WilsonTorusTranslations

/-!
# The kernel of the three-dimensional translation action

Two distinct transverse directions are available. For a displacement
nonzero in coordinate l, choose a plaquette whose two parallel first
links have the same l-coordinate. The translated plaquette misses the
first of these links. Its trace therefore distinguishes the two tests.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open Slice
open scoped WilsonCylinder Fin.CommRing

variable {N k : ℕ} [NeZero N] [NeZero k]

/-- A loop with a distinguished edge can be separated from any word
omitting that edge. -/
theorem loop_separate (G : SpatialGraph) (hk : 2 ≤ k) (e : G.E)
    {w z : List (G.E × Bool)} (hw : e ∉ w.map Prod.fst) (hz : e ∉ z.map Prod.fst) :
    G.loopTrace k ((e,true)::w) ≠ G.loopTrace k z := by
  classical
  obtain ⟨y,hy⟩ := G.loop_lt hk e hw
  let g := G.hol y ((e,true)::w)
  let x : G.Links k := fun i => if e = i then g else 1
  have ht (u : List (G.E × Bool)) (h : e ∉ u.map Prod.fst) : G.hol x u = 1 :=
    G.hol_trivial x u fun i hi => if_neg (fun eq : e = i => h (eq ▸ hi))
  intro he
  have h := congrArg (fun f : C(G.Links k,ℝ) => f x) he
  change traceProbe k (G.hol x ((e,true)::w)) = traceProbe k (G.hol x z) at h
  rw [hol, ht w hw, mul_one, show x e = g by simp [x], ht z hz] at h
  exact hy.ne (h.trans (G.loop_one k []))

namespace Torus

theorem V_period {d : ℕ} (a : Fin d → ℤ) (ha : ∀ i, (a i : Fin N) = 0)
    (v : (torus d N).Hilbert k) : V a v = v := by
  have hs (x : FinBox d N) : site a x = x := by funext i; simp [site,ha]
  have he (e : PosEdge d N) : edge a e = e := by simp [edge, hs]
  refine (state_dense ((torus d N).μ k) ((torus d N).invariant k)).induction_on v
    (isClosed_eq (by fun_prop) continuous_id) ?_
  intro f
  change V a (vec d N k f) = vec d N k f
  rw [V_vec]
  refine congrArg (vec d N k) (Subtype.ext (ContinuousMap.ext fun x => ?_))
  rw [pull_apply, show links a x = x by funext e; exact congrArg x (he e)]

theorem moved_face (hN : 2 ≤ N) (hk : 2 ≤ k) (a : Fin 3 → ℤ) (l : Fin 3)
    (hl : (a l : Fin N) ≠ 0) :
    ∃ p, (torus 3 N).loopTrace k ((torus 3 N).word p) ≠
      (torus 3 N).loopTrace k ((torus 3 N).word (face a p)) := by
  obtain ⟨j,hj,hjl⟩ : ∃ j : Fin 3, 0 < j ∧ l ≠ j := by
    by_cases h : l = 1
    · exact ⟨2, by decide, h.symm ▸ (by decide : (1 : Fin 3) ≠ 2)⟩
    · exact ⟨1, by decide, h⟩
  let p : ConcretePlaquette 3 N := ⟨0,0,j,hj⟩
  have hp : p.site ≠ p.site.shift p.dir2 := by
    intro he
    have hh := congrArg (fun x : FinBox 3 N => (x p.dir2).val) he
    change 0 = ((p.site.shift p.dir2) p.dir2).val at hh
    simp only [FinBox.shift, if_true] at hh
    change 0 = (0 + 1) % N at hh
    rw [Nat.mod_eq_of_lt (by omega)] at hh
    omega
  have h₀ : p.site ≠ (face a p).site := by
    intro he
    apply hl
    simpa [p,face,site] using congrFun he.symm l
  have h₂ : p.site ≠ (face a p).site.shift p.dir2 := by
    intro he
    apply hl
    simpa [p,face,site,FinBox.shift,hjl] using congrFun he.symm l
  have hd := ne_of_lt p.hlt
  let dir (e : PosEdge 3 N) := e.val.dir
  let src (e : PosEdge 3 N) := e.val.source
  refine ⟨p,(torus 3 N).loop_separate hk (p.edges 0).pos
    (w := [((p.edges 1).pos,true), ((p.edges 2).pos,false), ((p.edges 3).pos,false)]) ?_ ?_⟩
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro (he|he|he)
    · exact hd (congrArg dir he)
    · exact hp (congrArg src he)
    · exact hd (congrArg dir he)
  · change (p.edges 0).pos ∉ (rectangle ((face a p).edges 0).pos ((face a p).edges 1).pos
      ((face a p).edges 2).pos ((face a p).edges 3).pos).map Prod.fst
    simp only [rectangle,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro (he|he|he|he)
    · exact h₀ (congrArg src he)
    · exact hd (congrArg dir he)
    · exact h₂ (congrArg src he)
    · exact hd (congrArg dir he)

theorem V_kernel (hN : 2 ≤ N) (hk : 2 ≤ k) (a : Fin 3 → ℤ) :
    (∀ v : (torus 3 N).Hilbert k, V a v = v) ↔ ∀ i, (a i : Fin N) = 0 := by
  refine ⟨fun h i => ?_, V_period a⟩
  by_contra hi
  obtain ⟨p,hp⟩ := moved_face hN hk a i hi
  let f : (torus 3 N).invariant k :=
    ⟨_, (torus 3 N).loop_invariant ((torus 3 N).closed p)⟩
  have he := h (vec 3 N k f)
  rw [V_vec] at he
  have e : inc ((torus 3 N).μ k) (pull a f).val = inc ((torus 3 N).μ k) f.val :=
    congrArg Subtype.val he
  have hf := ContinuousMap.toLp_injective ((torus 3 N).μ k) (𝕜 := ℝ) e
  apply hp
  refine hf.symm.trans (ContinuousMap.ext fun x => ?_)
  exact congrArg (traceProbe k) (hol_links a x p)

end Torus
end YangMills.OS.SpatialGraph
