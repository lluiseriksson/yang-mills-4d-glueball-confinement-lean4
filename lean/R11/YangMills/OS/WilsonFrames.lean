import YangMills.OS.WilsonHypercubic

/-!
# Wilson words and reflected correlations in every lattice frame

The moved letter records the base of its positive representative even
when reflection reverses the traversal. In a reflected pair the second
test is translated along the actual transformed displacement.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

structure LatticeFrame where
  origin : Point
  axes : Equiv.Perm Axis
  reversed : Finset Axis

namespace LatticeFrame

variable (b : LatticeFrame) {k : ℕ}

def displacement (z : Point) := permutePoint b.axes (mirrorPoint b.reversed z)

def field : Config k → Config k := motion b.origin b.axes b.reversed

theorem displacement_add (x y : Point) :
    b.displacement (x+y) = b.displacement x + b.displacement y := by
  unfold displacement
  rw [← map_add]
  apply congrArg
  have e (x y : Point) (j : Axis) : coordAt (x+y) j = coordAt x j + coordAt y j := by
    cases j <;> rfl
  apply point_ext
  intro j
  by_cases h : j ∈ b.reversed <;> simp [e,h,add_comm]

@[simp] theorem displacement_zero : b.displacement 0 = 0 := by
  simpa using (b.displacement_add 0 0).symm

theorem link_field (w : Config k) (x : Point) (i : Axis) :
    linkAt (b.field w) x i =
      if i ∈ b.reversed then (linkAt w (b.displacement x + b.origin - basis (b.axes i)) (b.axes i))⁻¹
      else linkAt w (b.displacement x + b.origin) (b.axes i) :=
  link_motion _ _ _ _ _ _

theorem field_shift (w : Config k) (z : Point) :
    b.field (spacetimeShift (b.displacement z) w) = spacetimeShift z (b.field w) := by
  have e (v : Config k) (a x : Point) (i : Axis) :
      linkAt (spacetimeShift a v) x i = linkAt v (x+a) i := rfl
  apply links_ext
  intro x i
  simp only [e,link_field,displacement_add,sub_add_eq_add_sub,
    add_right_comm (b.displacement x) b.origin]

def letter (l : Letter) : Letter :=
  let i := b.axes l.direction
  let y := b.displacement l.site + b.origin
  if l.direction ∈ b.reversed then ⟨y - basis i,i,!l.positive⟩ else ⟨y,i,l.positive⟩

theorem eval_letter (w : Config k) (l : Letter) : (b.letter l).eval w = l.eval (b.field w) := by
  have e (q : Letter) (v : Config k) :
      q.eval v = if q.positive then linkAt v q.site q.direction else (linkAt v q.site q.direction)⁻¹ := by
    rcases q with ⟨x,_|j,c⟩ <;> rfl
  rw [e,e,link_field]
  by_cases h : l.direction ∈ b.reversed <;> cases hp : l.positive <;> simp [letter,h,hp]

theorem transport_map (w : Config k) (ls : List Letter) :
    transport (ls.map b.letter) w = transport ls (b.field w) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons,transport,eval_letter,ih]

variable [NeZero k] {μ : ProbabilityMeasure (Config k)}

omit [NeZero k] in
theorem preserving (h : Hypercubic μ) :
    MeasurePreserving b.field (μ : Measure (Config k)) (μ : Measure (Config k)) :=
  h _ _ _

theorem word_mean (h : Hypercubic μ) (ls : List Letter) :
    meanℂ μ (wilsonWord k (ls.map b.letter)) = meanℂ μ (wilsonWord k ls) := by
  have e := b.preserving h
  have f : (wilsonWord k (ls.map b.letter) : Config k → ℂ) =
      fun w => wilsonWord k ls (b.field w) := by
    funext w
    simp [wilsonWord,b.transport_map]
  rw [f,meanℂ,← integral_map e.measurable.aemeasurable
    (wilsonWord k ls).continuous.aestronglyMeasurable,e.map_eq]
  rfl

omit [NeZero k] in
theorem expect_field (h : Hypercubic μ) {F : Config k → ℝ} (hf : Continuous F) :
    expect μ (fun w => F (b.field w)) = expect μ F := by
  have e := b.preserving h
  rw [expect,← integral_map e.measurable.aemeasurable hf.aestronglyMeasurable,e.map_eq]
  rfl

def pairing (μ : ProbabilityMeasure (Config k)) (f g : Test k) (a : Lattice 3) (n : ℕ) :=
  expect μ fun w => f (past (b.field w)) *
    g (future (b.field (spacetimeShift (b.displacement (a,n)) w)))

theorem pairing_eq (h : Hypercubic μ) (f g : Test k) (a : Lattice 3) (n : ℕ) :
    b.pairing μ f g a n =
      expect μ (fun w => f (past w) * g (future (spacetimeShift (a,n) w))) := by
  simp only [pairing,b.field_shift]
  exact b.expect_field h (F := fun w => f (past w) * g (future (spacetimeShift (a,n) w)))
    (by fun_prop)

end LatticeFrame
end YangMills.OS.SpatialGraph.Thermo
