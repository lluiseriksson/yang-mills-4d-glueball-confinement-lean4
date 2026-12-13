import YangMills.OS.WilsonCharge

/-!
# Rectangular Wilson words in the four-dimensional infinite lattice

The base stored in a backward letter is the base of its positive
representative. The path and crossing computations below use this
convention for both spatial and time links.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open TwoSided Finset Center
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

def outward (x : Point) (i : Axis) : ℕ → List Letter
  | 0 => []
  | n+1 => outward x i n ++ [⟨x + n • basis i,i,true⟩]

def inward (x : Point) (i : Axis) : ℕ → List Letter
  | 0 => []
  | n+1 => ⟨x + n • basis i,i,false⟩ :: inward x i n

/-- Walk from x along i, along j, then return along -i and -j. -/
def rectangleWord (x : Point) (i j : Axis) (a b : ℕ) : List Letter :=
  outward x i a ++ outward (x + a • basis i) j b ++
  inward (x + b • basis j) i a ++ inward x j b

theorem rectangle_unit (x : Point) (i j : Axis) :
    rectangleWord x i j 1 1 = Center.square x i j := by
  simp [rectangleWord,outward,inward,Center.square]

/-- Every edge must start at the current vertex and the empty suffix
must end at the specified final vertex. -/
def Walks : Point → Point → List Letter → Prop
  | x, y, [] => x = y
  | x, y, l :: ls =>
    x = (if l.positive then l.site else l.site + basis l.direction) ∧
    Walks (if l.positive then l.site + basis l.direction else l.site) y ls

theorem Walks.append {x y z : Point} {p q : List Letter}
    (hp : Walks x y p) (hq : Walks y z q) : Walks x z (p ++ q) := by
  induction p generalizing x with
  | nil =>
    rw [Walks] at hp
    rwa [hp,List.nil_append]
  | cons l p ih =>
    rw [Walks] at hp
    exact ⟨hp.1,ih hp.2⟩

theorem walks_outward (x : Point) (i : Axis) (n : ℕ) :
    Walks x (x + n • basis i) (outward x i n) := by
  induction n with
  | zero => simp [outward,Walks]
  | succ n ih =>
    rw [outward]
    apply ih.append
    simp [Walks,add_smul,add_assoc]

theorem walks_inward (x : Point) (i : Axis) (n : ℕ) :
    Walks (x + n • basis i) x (inward x i n) := by
  induction n with
  | zero => simp [inward,Walks]
  | succ n ih =>
    rw [inward,Walks]
    exact ⟨by simp [add_smul,add_assoc],ih⟩

theorem rectangle_closed (x : Point) (i j : Axis) (a b : ℕ) :
    Walks x x (rectangleWord x i j a b) := by
  have e := walks_inward (x + b • basis j) i a
  rw [add_right_comm] at e
  exact (((walks_outward x i a).append (walks_outward _ j b)).append e).append
    (walks_inward x j b)

theorem rectangle_length (x : Point) (i j : Axis) (a b : ℕ) :
    (rectangleWord x i j a b).length = 2 * (a + b) := by
  have h (y : Point) (d : Axis) (n : ℕ) :
      (outward y d n).length = n ∧ (inward y d n).length = n := by
    induction n with
    | zero => simp [outward,inward]
    | succ n ih => simp [outward,inward,ih]
  simp only [rectangleWord,List.length_append,fun y d n => (h y d n).1,fun y d n => (h y d n).2]
  omega

def rectangleCells (x : Point) (i j : Axis) (a b : ℕ) : Finset Cell :=
  Ico (coordAt x i) (coordAt x i + a) ×ˢ Ico (coordAt x j) (coordAt x j + b)

theorem rectangle_area (x : Point) (i j : Axis) (a b : ℕ) :
    (rectangleCells x i j a b).card = a * b := by
  simp [rectangleCells,Int.card_Ico]

namespace Center

theorem flux_outward (i : Axis) (s : Set Point) (x : Point) (d : Axis) (a : ℕ) :
    flux i s (outward x d a) = ∑ n ∈ range a, hit i s (x + n • basis d) d := by
  induction a with
  | zero => simp [outward,flux]
  | succ a ih =>
    rw [outward,flux_append,ih,sum_range_succ]
    simp [flux,crossing]

theorem flux_inward (i : Axis) (s : Set Point) (x : Point) (d : Axis) (a : ℕ) :
    flux i s (inward x d a) = -flux i s (outward x d a) := by
  induction a with
  | zero => simp [inward,outward,flux]
  | succ a ih =>
    rw [inward,outward,flux_append,neg_add_rev,← ih]
    simp [flux,crossing]

theorem coord_along (x : Point) (i d : Axis) (n : ℕ) :
    coordAt (x + n • basis d) i = coordAt x i + if i = d then (n : ℤ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_smul,one_smul,← add_assoc,coord_add,ih,coord_basis]
    split <;> omega

/-- A projected interior cell sees exactly one bottom edge and no
other edge of the boundary. -/
theorem rectangle_flux (x : Point) {i j : Axis} (hij : i ≠ j) (a b : ℕ)
    {p : Cell} (hp : p ∈ rectangleCells x i j a b) :
    flux i (sheet i j p) (rectangleWord x i j a b) = 1 := by
  simp only [rectangleCells,mem_product,mem_Ico] at hp
  let r := (p.1 - coordAt x i).toNat
  have hr : r ∈ range a := by rw [mem_range]; unfold r; omega
  have bottom (n : ℕ) : hit i (sheet i j p) (x + n • basis i) i =
      if n = r then 1 else 0 := by
    simp only [hit,sheet,Set.mem_setOf_eq,coord_along,Ne.symm hij,↓reduceIte]
    simp only [true_and,add_zero,hp.2.1,and_true]
    unfold r
    split_ifs <;> omega
  have top (n : ℕ) : hit i (sheet i j p) (x + b • basis j + n • basis i) i = 0 := by
    simp only [hit,sheet,Set.mem_setOf_eq,coord_along,Ne.symm hij,hij,↓reduceIte]
    split <;> omega
  have side (y : Point) : hit i (sheet i j p) y j = 0 := by simp [hit,Ne.symm hij]
  simp only [rectangleWord,flux_append,flux_inward,flux_outward,top,bottom,side]
  simp [hr]

theorem rectangle_charged {k : ℕ} [NeZero k] (x : Point) {i j : Axis} (hij : i ≠ j)
    (a b : ℕ) :
    Charged i j (rectangleCells x i j a b) (wilsonWord k (rectangleWord x i j a b)) := by
  refine ⟨word_eigen _ _,fun p hp w => ?_⟩
  rw [word_twist,rectangle_flux x hij a b hp,zpow_one]

end Center
end YangMills.OS.SpatialGraph.Thermo
