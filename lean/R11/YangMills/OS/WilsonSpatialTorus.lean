import YangMills.OS.WilsonUniformGap
import YangMills.L1_GibbsMeasure.ConnectedEntropy

/-!
# Growing spatial tori with open vacuum time

The links and faces are the positive edges and concrete plaquettes from
the lattice library. Its through-edge entropy estimate controls the load.
No period is imposed on the time direction.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open GaugeConfig Finset
open scoped WilsonCylinder

local instance : DecidableEq ladder.E := inferInstanceAs (DecidableEq (Fin 7))
local instance : DecidableEq cube.E := inferInstanceAs (DecidableEq (Fin 12))

theorem ladder_load : ∀ e, ladder.load e ≤ 9 := by
  change ∀ e : Fin 7, ladder.load e ≤ 9
  decide

theorem cube_load : ∀ e, cube.load e = 9 := by
  change ∀ e : Fin 12, cube.load e = 9
  decide

def torus (d N : ℕ) [NeZero N] : SpatialGraph where
  V := FinBox d N
  E := PosEdge d N
  F := ConcretePlaquette d N
  src e := e.val.source
  dst e := e.val.source.shift e.val.dir
  base p := p.site
  word p := rectangle (p.edges 0).pos (p.edges 1).pos (p.edges 2).pos (p.edges 3).pos
  closed p := ⟨rfl,rfl,FinBox.shift_comm p.site p.dir1 p.dir2 (ne_of_lt p.hlt),rfl,rfl⟩

variable {d N k : ℕ} [NeZero N] [NeZero k] {β : ℝ}

local instance torusDecEq (d N : ℕ) [NeZero N] : DecidableEq (torus d N).E :=
  inferInstanceAs (DecidableEq (PosEdge d N))

theorem torus_connected (d N : ℕ) [NeZero N] : (torus d N).Connected := by
  intro u v
  let r (x : FinBox d N) := ∃ w, (torus d N).Walk u w x
  have he (x : FinBox d N) (i : Fin d) : r (x.shift i) = r x := by
    let e : (torus d N).E := ⟨⟨x,i,true⟩,rfl⟩
    apply propext
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w ++ [(e,false)],(torus d N).walk_append hw ⟨rfl,rfl⟩⟩
    · rintro ⟨w,hw⟩
      exact ⟨w ++ [(e,true)],(torus d N).walk_append hw ⟨rfl,rfl⟩⟩
  have hr := FinBox.eq_default_of_shift_invariant r he
  change r v
  rw [hr v,← hr u]
  exact ⟨[],rfl⟩

theorem torus_links (d N : ℕ) [NeZero N] : Fintype.card (torus d N).E = N^d * d := by
  let e : PosEdge d N ≃ FinBox d N × Fin d :=
    ⟨fun a => (a.val.source,a.val.dir),fun p => ⟨⟨p.1,p.2,true⟩,rfl⟩,
      by rintro ⟨⟨x,i,b⟩,h⟩; cases h; rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (by rw [Fintype.card_prod,card_finBox,Fintype.card_fin])

omit [NeZero k] in
theorem torus_holonomy [NeZero d] (x : PosEdge d N → Color k) (p : ConcretePlaquette d N) :
    (torus d N).hol x ((torus d N).word p) = plaquetteHolonomy (gaugeConfigMEquiv x) p := by
  change x (p.edges 0).pos * (x (p.edges 1).pos * ((x (p.edges 2).pos)⁻¹ *
    ((x (p.edges 3).pos)⁻¹ * 1))) = posToFun x (p.edges 0) * posToFun x (p.edges 1) *
      posToFun x (p.edges 2) * posToFun x (p.edges 3)
  simp [posToFun,ConcretePlaquette.edges,ConcreteEdge.pos,mul_assoc]

theorem torus_action [NeZero d] (x : PosEdge d N → Color k) :
    (torus d N).potential k x = wilsonAction (traceProbe k) (gaugeConfigMEquiv x) := by
  rw [potential_apply]
  exact Finset.sum_congr rfl fun p _ => congrArg (traceProbe k) (torus_holonomy x p)

theorem torus_face (hd : 2 ≤ d) (hN : 2 ≤ N) : (torus d N).HasFaceWitness := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let p : ConcretePlaquette d N := ⟨default,i,j,by exact Nat.zero_lt_one⟩
  have h : p.site ≠ p.site.shift p.dir2 := by
    intro he
    have hh := congrArg (fun x : FinBox d N => (x p.dir2).val) he
    change 0 = ((p.site.shift p.dir2) p.dir2).val at hh
    simp only [FinBox.shift,if_true] at hh
    change 0 = (0 + 1) % N at hh
    rw [Nat.mod_eq_of_lt (by omega)] at hh
    omega
  refine ⟨p,(p.edges 0).pos,[((p.edges 1).pos,true),((p.edges 2).pos,false),
    ((p.edges 3).pos,false)],rfl,?_⟩
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rintro (he|he|he)
  · exact (ne_of_lt p.hlt) (congrArg (fun e : PosEdge d N => e.val.dir) he)
  · exact h (congrArg (fun e : PosEdge d N => e.val.source) he)
  · exact (ne_of_lt p.hlt) (congrArg (fun e : PosEdge d N => e.val.dir) he)

theorem torus_load (d N : ℕ) [NeZero N] (e : (torus d N).E) :
    (torus d N).load e ≤ 1 + 16*d := by
  rw [load,Fintype.sum_sum_type]
  have hs (p : ConcretePlaquette d N) :
      (torus d N).scope (.inr p) = plaquetteSupport p := by
    ext a
    simp [scope,torus,rectangle,plaquetteSupport]
    rfl
  have hc (p : ConcretePlaquette d N) : (plaquetteSupport p).card ≤ 4 := by
    unfold plaquetteSupport
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  refine add_le_add ?_ ?_
  · simp [scope]
  · change (∑ p : ConcretePlaquette d N, if e ∈ (torus d N).scope (.inr p)
        then ((torus d N).scope (.inr p)).card else 0) ≤ _
    simp_rw [hs]
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ 4 (fun p _ => hc p)).trans ?_
    rw [smul_eq_mul]
    rw [show 16 * d = (4 * d) * 4 by ring]
    exact Nat.mul_le_mul_right _ (card_plaquettesThroughEdge_le (d := d) (N := N) e)

/-- Uniform in the spatial side and color count. The time axis is open.
The strict lower bound is qualitative. -/
theorem sun_torus_strong_gap (hd : 2 ≤ d) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ window (1 + 16*d)) (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    TransferGap ((torus d N).transfer k hb.le) ((torus d N).vacuum k hb.le) (1/2) ∧
    0 < ‖projectedTransfer ((torus d N).transfer k hb.le) ((torus d N).vacuum k hb.le)‖ := by
  have ht := sun_uniform_strong_gap (fun _ : Unit => torus d N)
    (by omega : 0 < 1 + 16*d) (fun _ => torus_load d N) k hb hw ()
  exact ⟨ht,(torus d N).projected_pos ((torus d N).cycle_of_face (torus_face hd hN)) hk hb⟩

theorem sun_3d_uniform_gap (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ window 49) :
    ∀ N : ℕ, ∀ [NeZero N], 2 ≤ N →
      TransferGap ((torus 3 N).transfer k hb.le) ((torus 3 N).vacuum k hb.le) (1/2) ∧
      0 < ‖projectedTransfer ((torus 3 N).transfer k hb.le) ((torus 3 N).vacuum k hb.le)‖ :=
  fun N _ hN => sun_torus_strong_gap (d := 3) (by decide) hk hb hw N hN

end YangMills.OS.SpatialGraph
