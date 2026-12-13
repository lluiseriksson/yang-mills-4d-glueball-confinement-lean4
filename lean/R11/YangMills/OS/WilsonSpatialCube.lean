import YangMills.OS.WilsonGraphPath

/-!
# Two spatial plaquettes in 2+1 dimensions and six in 3+1 dimensions

Vertices 0,1,2,3 go around a unit square from its lower left corner.
Edges are stored in the positive coordinate directions. A face lists
bottom, right, top and left edges in its coordinate plane.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open scoped WilsonCylinder

def rectangle {E : Type} (b r t l : E) : List (E × Bool) :=
  [(b,true),(r,true),(t,false),(l,false)]

/-- Vertices 4 and 5 extend the bottom and top rows to the right.
The two faces share link 1 with opposite orientations. -/
def ladder : SpatialGraph where
  V := Fin 6
  E := Fin 7
  F := Fin 2
  src := ![0,1,3,0,1,4,2]
  dst := ![1,2,2,3,4,5,5]
  base := ![0,1]
  word := ![rectangle 0 1 2 3, rectangle 4 5 6 1]
  closed := by
    intro i
    fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Two xy layers with the same numbering offset by four. Edges 8..11
connect corresponding vertices. The face order is xy, xy, xz, xz, yz, yz.
These twelve links all lie in a single spatial slice. -/
def cube : SpatialGraph where
  V := Fin 8
  E := Fin 12
  F := Fin 6
  src := ![0,1,3,0, 4,5,7,4, 0,1,2,3]
  dst := ![1,2,2,3, 5,6,6,7, 4,5,6,7]
  base := ![0,4,0,3,0,1]
  word := ![rectangle 0 1 2 3, rectangle 4 5 6 7,
    rectangle 0 9 4 8, rectangle 2 10 6 11, rectangle 3 11 7 8, rectangle 1 10 5 9]
  closed := by
    intro i
    fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem connected_via (G : SpatialGraph) (o : G.V)
    (toRoot fromRoot : G.V → List (G.E × Bool))
    (ht : ∀ i, G.Walk i (toRoot i) o) (hf : ∀ i, G.Walk o (fromRoot i) i) :
    G.Connected := fun i j => ⟨_,G.walk_append (ht i) (hf j)⟩

theorem ladder_connected : ladder.Connected := by
  refine ladder.connected_via (0 : Fin 6)
    (![[],[(0,false)],[(1,false),(0,false)],[(3,false)],[(4,false),(0,false)],
      [(5,false),(4,false),(0,false)]] : Fin 6 → List (Fin 7 × Bool))
    (![[],[(0,true)],[(0,true),(1,true)],[(3,true)],[(0,true),(4,true)],
      [(0,true),(4,true),(5,true)]] : Fin 6 → List (Fin 7 × Bool)) ?_ ?_ <;>
    intro i <;> change Fin 6 at i <;> fin_cases i <;>
    first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨rfl,rfl,rfl⟩ | exact ⟨rfl,rfl,rfl,rfl⟩

theorem cube_connected : cube.Connected := by
  refine cube.connected_via (0 : Fin 8)
    (![[],[(0,false)],[(1,false),(0,false)],[(3,false)],[(8,false)],[(9,false),(0,false)],
      [(10,false),(1,false),(0,false)],[(11,false),(3,false)]] : Fin 8 → List (Fin 12 × Bool))
    (![[],[(0,true)],[(0,true),(1,true)],[(3,true)],[(8,true)],[(0,true),(9,true)],
      [(0,true),(1,true),(10,true)],[(3,true),(11,true)]] : Fin 8 → List (Fin 12 × Bool)) ?_ ?_ <;>
    intro i <;> change Fin 8 at i <;> fin_cases i <;>
    first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨rfl,rfl,rfl⟩ | exact ⟨rfl,rfl,rfl,rfl⟩

theorem ladder_face : ladder.HasFaceWitness := by
  refine ⟨(0 : Fin 2),(0 : Fin 7),([(1,true),(2,false),(3,false)] : List (Fin 7 × Bool)),rfl,?_⟩
  change (0 : Fin 7) ∉ [1,2,3]
  decide

theorem cube_face : cube.HasFaceWitness := by
  refine ⟨(0 : Fin 6),(0 : Fin 12),([(1,true),(2,false),(3,false)] : List (Fin 12 × Bool)),rfl,?_⟩
  change (0 : Fin 12) ∉ [1,2,3]
  decide

theorem ladder_rate (β : ℝ) : ladder.rate β = 1 - Real.exp (-14*β) := by
  unfold rate
  rw [show Fintype.card ladder.E = 7 from Fintype.card_fin 7]
  norm_num

theorem cube_rate (β : ℝ) : cube.rate β = 1 - Real.exp (-24*β) := by
  unfold rate
  rw [show Fintype.card cube.E = 12 from Fintype.card_fin 12]
  norm_num

variable {k : ℕ} [NeZero k] {β : ℝ}

theorem sun_ladder_strict_gap (hk : 2 ≤ k) (hb : 0 < β) :
    TransferGap (ladder.transfer k hb.le) (ladder.vacuum k hb.le) (1 - Real.exp (-14*β)) ∧
    0 < ‖projectedTransfer (ladder.transfer k hb.le) (ladder.vacuum k hb.le)‖ ∧
    (∃ x y, ladder.mass k β x < ladder.mass k β y) ∧
    ∃ x y, (ladder.ground k hb.le).ψ.val x ≠ (ladder.ground k hb.le).ψ.val y := by
  rw [← ladder_rate]
  obtain ⟨ht,hp⟩ := ladder.sun_graph_strict_gap (ladder.cycle_of_face ladder_face) hk hb
  exact ⟨ht,hp,ladder.mass_varies ladder_face hk hb,ladder.vacuum_varies ladder_face hk hb⟩

theorem sun_spatial_cube_strict_gap (hk : 2 ≤ k) (hb : 0 < β) :
    TransferGap (cube.transfer k hb.le) (cube.vacuum k hb.le) (1 - Real.exp (-24*β)) ∧
    0 < ‖projectedTransfer (cube.transfer k hb.le) (cube.vacuum k hb.le)‖ ∧
    (∃ x y, cube.mass k β x < cube.mass k β y) ∧
    ∃ x y, (cube.ground k hb.le).ψ.val x ≠ (cube.ground k hb.le).ψ.val y := by
  rw [← cube_rate]
  obtain ⟨ht,hp⟩ := cube.sun_graph_strict_gap (cube.cycle_of_face cube_face) hk hb
  exact ⟨ht,hp,cube.mass_varies cube_face hk hb,cube.vacuum_varies cube_face hk hb⟩

end YangMills.OS.SpatialGraph
