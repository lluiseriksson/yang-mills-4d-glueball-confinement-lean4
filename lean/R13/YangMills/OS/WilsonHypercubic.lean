import YangMills.OS.WilsonAxis
import YangMills.OS.WilsonTimeMirror

/-!
# The full hypercubic group on the infinite-volume Wilson law

Reflect any subset of axes, permute the four axes, then translate. A
reflected positive link is read backwards from its other endpoint.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

def mirrorPoint (s : Finset Axis) (x : Point) :=
  fromCoords fun i => if i ∈ s then -coordAt x i else coordAt x i

@[simp] theorem coord_mirror (s : Finset Axis) (x : Point) (i : Axis) :
    coordAt (mirrorPoint s x) i = if i ∈ s then -coordAt x i else coordAt x i := coord_from _ _

theorem mirror_insert {i : Axis} {s : Finset Axis} (hi : i ∉ s) (x : Point) :
    mirrorPoint (Insert.insert i s) x = mirrorPoint s (mirrorPoint {i} x) := by
  apply point_ext
  intro j
  by_cases e : j = i
  · simp [e,hi]
  · simp [e]

theorem mirror_sub_basis {i : Axis} {s : Finset Axis} (hi : i ∉ s) (x : Point) :
    mirrorPoint s (x - basis i) = mirrorPoint s x - basis i := by
  have sub (x y : Point) (j : Axis) : coordAt (x-y) j = coordAt x j - coordAt y j := by
    cases j <;> rfl
  apply point_ext
  intro j
  by_cases e : j = i
  · simp [sub,e,hi]
  · simp [sub,coord_basis,e]

variable {k : ℕ}

def mirrorField (s : Finset Axis) (w : Config k) : Config k :=
  assemble fun x => blockOf fun i =>
    if i ∈ s then (linkAt w (mirrorPoint s x - basis i) i)⁻¹ else linkAt w (mirrorPoint s x) i

theorem link_mirror (s : Finset Axis) (w : Config k) (x : Point) (i : Axis) :
    linkAt (mirrorField s w) x i =
    if i ∈ s then (linkAt w (mirrorPoint s x - basis i) i)⁻¹ else linkAt w (mirrorPoint s x) i := by
  cases i <;> rfl

theorem mirrorField_insert {i : Axis} {s : Finset Axis} (hi : i ∉ s) :
    mirrorField (k := k) (Insert.insert i s) = mirrorField {i} ∘ mirrorField s := by
  funext w
  apply links_ext
  intro x j
  by_cases e : j = i
  · subst j
    simp [link_mirror,hi,mirror_insert hi,mirror_sub_basis hi]
  · simp [link_mirror,e,mirror_insert hi]

theorem mirrorField_time : mirrorField (k := k) {none} = timeMirror := by
  have e (x : Point) : mirrorPoint {none} x = (x.1,-x.2) := by
    apply point_ext
    intro i
    rw [coord_mirror]
    cases i <;> simp [coordAt]
  funext w
  apply links_ext
  intro x i
  rw [link_mirror,e]
  cases i <;> simp [linkAt,component,basis,up,read,timeMirror]

theorem mirrorField_conj (p : Equiv.Perm Axis) (i : Axis) :
    mirrorField (k := k) {i} =
      permuteField p ∘ mirrorField {p i} ∘ permuteField p.symm := by
  have e (x : Point) :
      permutePoint p.symm (mirrorPoint {p i} (permutePoint p x)) = mirrorPoint {i} x := by
    apply point_ext
    intro j
    simp
  funext w
  apply links_ext
  intro x j
  simp [link_mirror,e]

/-- Pullback by x ↦ p (mirrorPoint s x) + a on sites. -/
def motion (a : Point) (p : Equiv.Perm Axis) (s : Finset Axis) : Config k → Config k :=
  mirrorField s ∘ permuteField p ∘ spacetimeShift a

theorem link_motion (a : Point) (p : Equiv.Perm Axis) (s : Finset Axis)
    (w : Config k) (x : Point) (i : Axis) :
    let y := permutePoint p (mirrorPoint s x) + a
    linkAt (motion a p s w) x i =
      if i ∈ s then (linkAt w (y - basis (p i)) (p i))⁻¹ else linkAt w y (p i) := by
  have e (z : Point) (j : Axis) : linkAt (spacetimeShift a w) z j = linkAt w (z+a) j := rfl
  simp [motion,link_mirror,e,sub_add_eq_add_sub]

variable [NeZero k] {β : ℝ} {hb : 0 < β} {μ : ProbabilityMeasure (Config k)}
  {φ : ℕ → ℕ}

def Hypercubic (μ : ProbabilityMeasure (Config k)) : Prop :=
  ∀ a p s, MeasurePreserving (motion a p s) (μ : Measure (Config k)) (μ : Measure (Config k))

theorem Limit.mirrors (L : Limit hb φ μ) (hw : β ≤ Real.log (393/392) / 4) (s : Finset Axis) :
    MeasurePreserving (mirrorField s) (μ : Measure (Config k)) (μ : Measure (Config k)) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : mirrorField (k := k) ∅ = id := by
      have ep (x : Point) : mirrorPoint ∅ x = x := point_ext fun j => by simp
      funext w
      exact links_ext fun x i => by simp [link_mirror,ep]
    rw [e]
    exact MeasurePreserving.id _
  | @insert i s hi ih =>
    rw [mirrorField_insert hi,mirrorField_conj (Equiv.swap i none) i,
      Equiv.swap_apply_left,mirrorField_time]
    exact ((L.dlr.permutation hb hw _).comp
      ((timeMirror_preserving L.massive).comp (L.dlr.permutation hb hw _))).comp ih

theorem Limit.hypercubic (L : Limit hb φ μ) (hw : β ≤ Real.log (393/392) / 4) :
    Hypercubic μ := fun a p s =>
  (L.mirrors hw s).comp ((L.dlr.permutation hb hw p).comp
    (preserving_of_tests (continuous_shift a) fun F => L.dlr.translations hb hw a F.continuous))

end YangMills.OS.SpatialGraph.Thermo
