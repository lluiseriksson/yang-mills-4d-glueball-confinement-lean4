import YangMills.OS.WilsonAreaLaw

/-! # Products along the four oriented sides of a rectangle -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ}

theorem transport_append (p q : List Letter) (w : Config k) :
    transport (p ++ q) w = transport p w * transport q w := by
  induction p with
  | nil => simp [transport]
  | cons l p ih => simp only [List.cons_append,transport,ih,mul_assoc]

def leg (w : Config k) (x : Point) (i : Axis) (n : ℕ) := transport (outward x i n) w

theorem leg_succ (w : Config k) (x : Point) (i : Axis) (n : ℕ) :
    leg w x i (n+1) = leg w x i n * linkAt w (x + n • basis i) i := by
  unfold leg
  rw [outward,transport_append,transport,transport,mul_one]
  cases i <;> rfl

theorem leg_first (w : Config k) (x : Point) (i : Axis) (n : ℕ) :
    leg w x i (n+1) = linkAt w x i * leg w (x + basis i) i n := by
  induction n with
  | zero => simp [leg_succ,show ∀ z, leg w z i 0 = 1 from fun _ => rfl]
  | succ n ih =>
    rw [leg_succ,ih,leg_succ,mul_assoc,add_smul,one_smul,add_comm (n • basis i),add_assoc]

theorem inward_leg (w : Config k) (x : Point) (i : Axis) (n : ℕ) :
    transport (inward x i n) w = (leg w x i n)⁻¹ := by
  induction n with
  | zero => exact (inv_one.symm : (1 : Color k) = 1⁻¹)
  | succ n ih =>
    rw [inward,transport,ih,leg_succ,mul_inv_rev]
    cases i <;> rfl

theorem rectangle_transport (w : Config k) (x : Point) (i j : Axis) (a b : ℕ) :
    transport (rectangleWord x i j a b) w =
      leg w x i a * leg w (x + a • basis i) j b *
        (leg w (x + b • basis j) i a)⁻¹ * (leg w x j b)⁻¹ := by
  simp only [rectangleWord,transport_append,inward_leg,leg]

variable [NeZero k]

/-- Complex normalized Wilson expectation at the origin along space axis 0 and time. -/
def staticLoop (μ : ProbabilityMeasure (Config k)) (R T : ℕ) :=
  meanℂ μ (wilsonWord k (rectangleWord 0 (some 0) none R T))

theorem staticLoop_zero (μ : ProbabilityMeasure (Config k)) (R : ℕ) : staticLoop μ R 0 = 1 := by
  have e (w : Config k) (x : Point) : leg w x none 0 = 1 := rfl
  simp only [staticLoop,meanℂ,wilsonWord,ContinuousMap.coe_mk,rectangle_transport,e,
    zero_smul,add_zero,mul_one,inv_one,mul_inv_cancel]
  simp [NeZero.ne k]

end YangMills.OS.SpatialGraph.Thermo
