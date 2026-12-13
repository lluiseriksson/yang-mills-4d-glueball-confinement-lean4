import YangMills.OS.WilsonField

/-! # The Wilson interaction grouped by base point

A site carries the three outgoing spatial links and the outgoing time
link. All six positive plaquettes based there use only five such sites.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

abbrev Point := Lattice 3 × ℤ
abbrev Block (k : ℕ) := (Fin 3 → Color k) × Color k

def unitDir (i : Fin 3) : Lattice 3 := Pi.single i 1

def spatialSteps : Finset (Lattice 3) := Insert.insert 0 (univ.image unitDir)
def up : Point := (0,1)
def steps : Finset Point := Insert.insert up (spatialSteps.image fun u => (u,0))

def stencil (z : Point) := steps.image (fun d => z + d)
def roots (z : Point) := steps.image (fun d => z - d)

theorem mem_roots {a z : Point} : a ∈ roots z ↔ z ∈ stencil a := by
  simp only [roots,stencil,mem_image]
  exact exists_congr fun d => and_congr_right fun _ => by
    constructor <;> intro h <;> rw [← h] <;> abel

theorem steps_card : steps.card ≤ 5 := by
  have h : spatialSteps.card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (by simp)))
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans h))

theorem zero_step : (0 : Point) ∈ steps := by
  exact mem_insert_of_mem (mem_image.mpr ⟨0,mem_insert_self _ _,rfl⟩)

theorem dir_step (i : Fin 3) : (unitDir i,(0 : ℤ)) ∈ steps :=
  mem_insert_of_mem (mem_image.mpr ⟨_,mem_insert_of_mem (mem_image_of_mem unitDir (mem_univ i)),rfl⟩)

variable {k : ℕ}

def read (w : Config k) (z : Point) : Block k :=
  (fun i => w.1 z.2 (z.1,i), w.2 z.2 z.1)

def assemble (v : Point → Block k) : Config k :=
  (fun t e => (v (e.1,t)).1 e.2, fun t x => (v (x,t)).2)

@[simp] theorem read_assemble (v : Point → Block k) (z : Point) :
    read (assemble v) z = v z := rfl

theorem read_ext {w v : Config k} (h : ∀ z, read w z = read v z) : w = v :=
  congrArg assemble (funext h)

@[fun_prop] theorem continuous_read (z : Point) :
    Continuous (fun w : Config k => read w z) := by unfold read; fun_prop

@[fun_prop] theorem continuous_assemble : Continuous (assemble (k := k)) := by
  unfold assemble
  fun_prop

theorem read_mul (w v : Config k) (z : Point) :
    read (w*v) z = read w z * read v z := rfl

def pin (z : Point) (b : Block k) : Config k :=
  assemble fun x => if x = z then b else 1

@[fun_prop] theorem continuous_pin (z : Point) : Continuous (pin (k := k) z) := by
  apply continuous_assemble.comp
  apply continuous_pi
  intro x
  by_cases hx : x = z <;> simp only [hx,↓reduceIte] <;> fun_prop

theorem read_pin (z : Point) (b : Block k) (x : Point) :
    read (pin z b) x = if x = z then b else 1 := rfl

def spacetimeShift (z : Point) (w : Config k) := translate z.1 (move z.2 w)

@[fun_prop] theorem continuous_shift (z : Point) : Continuous (spacetimeShift (k := k) z) := by
  unfold spacetimeShift
  fun_prop

theorem read_shift (z : Point) (w : Config k) (x : Point) :
    read (spacetimeShift z w) x = read w (x+z) := rfl

abbrev Plane := {p : Fin 3 × Fin 3 // p.1 < p.2}

theorem planes : Fintype.card Plane = 3 := by decide

variable [NeZero k]

def spatialPart (b : Block k) (n : Fin 3 → Block k) :=
  ∑ ij : Plane, let i := ij.val.1; let j := ij.val.2
    traceProbe k (b.1 i * ((n i).1 j * (((n j).1 i)⁻¹ * ((b.1 j)⁻¹ * 1))))

def timePart (b : Block k) (n : Fin 3 → Block k) (y : Fin 3 → Color k) :=
  ∑ i, traceProbe k (b.1 i * (n i).2 * (y i)⁻¹ * b.2⁻¹)

def bundle (b : Block k) (n : Fin 3 → Block k) (y : Fin 3 → Color k) :=
  spatialPart b n + timePart b n y

def action (a : Point) (w : Config k) :=
  bundle (read w a) (fun i => read w (a+(unitDir i,0))) (read w (a+up)).1

omit [NeZero k] in
private theorem continuousSum {I : Type} {f : I → Config k → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, Continuous (f i)) : Continuous fun w => ∑ i ∈ s, f i w :=
  continuous_multiset_sum s.val h

@[fun_prop] theorem continuous_action (a : Point) : Continuous (action (k := k) a) := by
  have L (x : Point) (i : Fin 3) : Continuous (fun w : Config k => (read w x).1 i) :=
    (continuous_apply i).comp (continuous_read x).fst
  have P (ij : Plane) :=
    let i := ij.val.1
    let j := ij.val.2
    (traceProbe_continuous k).comp ((L a i).mul ((L (a+(unitDir i,0)) j).mul
      ((L (a+(unitDir j,0)) i).inv.mul ((L a j).inv.mul (continuous_const (y := 1))))))
  have Q (i : Fin 3) := (traceProbe_continuous k).comp
    ((((L a i).mul (continuous_read (a+(unitDir i,0))).snd).mul
      (L (a+up) i).inv).mul (continuous_read a).snd.inv)
  exact (continuousSum univ (fun ij _ => P ij)).add (continuousSum univ (fun i _ => Q i))

theorem action_bound (a : Point) (w : Config k) : |action a w| ≤ 6 := by
  unfold action bundle spatialPart timePart
  refine (abs_add_le _ _).trans (le_trans (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ => traceProbe_bound _)))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ => traceProbe_bound _)))) ?_)
  norm_num [planes]

theorem action_local (a : Point) {w v : Config k}
    (h : ∀ x ∈ stencil a, read w x = read v x) : action a w = action a v := by
  have he (d) (hd : d ∈ steps) : read w (a+d) = read v (a+d) := h _ (mem_image_of_mem (fun d => a+d) hd)
  have ha := he 0 zero_step
  rw [add_zero] at ha
  unfold action
  simp_rw [ha,he up (mem_insert_self _ _),fun i => he _ (dir_step i)]

theorem action_shift (a z : Point) (w : Config k) :
    action a (spacetimeShift z w) = action (a+z) w := by
  simp only [action,read_shift,add_right_comm a _ z]

def energy (A : Finset Point) (w : Config k) := ∑ a ∈ A, action a w

@[fun_prop] theorem continuous_energy (A : Finset Point) : Continuous (energy (k := k) A) :=
  continuousSum _ (fun a _ => continuous_action a)

theorem energy_shift (z : Point) (w : Config k) :
    energy (roots 0) (spacetimeShift z w) = energy (roots z) w := by
  have hinj (x : Point) : Function.Injective (fun d => x-d) := fun _ _ h => sub_right_inj.mp h
  unfold energy roots
  rw [sum_image (hinj 0).injOn,sum_image (hinj z).injOn]
  simp only [action_shift,zero_sub,neg_add_eq_sub]

/-- Local change of variables, formulated on continuous tests. -/
def LawAt (β : ℝ) (μ : ProbabilityMeasure (Config k)) (z : Point) : Prop :=
  ∀ (b : Block k) (F : Config k → ℝ), Continuous F →
    expect μ (fun w => Real.exp (-(β * energy (roots z) w)) * F (pin z b * w)) =
    expect μ (fun w => Real.exp (-(β * energy (roots z) w)) * F w)

def LocalLaw (β : ℝ) (μ : ProbabilityMeasure (Config k)) : Prop := ∀ z, LawAt β μ z

end YangMills.OS.SpatialGraph.Thermo
