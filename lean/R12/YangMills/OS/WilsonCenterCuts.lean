import YangMills.OS.WilsonAxis

/-!
# Center twists on parallel links

A twist on a set of bases multiplies each outgoing i-link there by
the same central generator. An oriented word picks up the corresponding
signed intersection number. No invariance of the Gibbs law under such
a twist is assumed.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k]

theorem norm_wilsonWord_le (ls : List Letter) (w : Config k) :
    ‖wilsonWord k ls w‖ ≤ 1 := by
  let U := transport ls w
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
  change ‖U.val.trace / (k : ℂ)‖ ≤ 1
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast NeZero.pos k),one_mul]
  change ‖∑ i, U.val i i‖ ≤ _
  exact (norm_sum_le _ _).trans ((sum_le_sum
    (fun i _ => entry_norm_bound_of_unitary hU i i)).trans_eq (by simp))

namespace Center

def generator (k : ℕ) [NeZero k] (i : Axis) : Block k :=
  blockOf fun d => if d = i then scalarCenterElement k else 1

open Classical in
def twist (i : Axis) (s : Set Point) : Config k :=
  assemble fun x => if x ∈ s then generator k i else 1

theorem twist_singleton (i : Axis) (x : Point) :
    twist i {x} = pin x (generator k i) := by
  apply read_ext
  intro y
  by_cases h : y = x <;> simp [twist,read_pin,h]

open Classical in
def hit (i : Axis) (s : Set Point) (x : Point) (d : Axis) : ℤ :=
  if d = i ∧ x ∈ s then 1 else 0

def crossing (i : Axis) (s : Set Point) (l : Letter) : ℤ :=
  if l.positive then hit i s l.site l.direction else -hit i s l.site l.direction

def flux (i : Axis) (s : Set Point) (ls : List Letter) : ℤ :=
  (ls.map (crossing i s)).sum

theorem flux_append (i : Axis) (s : Set Point) (p q : List Letter) :
    flux i s (p ++ q) = flux i s p + flux i s q := by simp [flux]

theorem link_twist (i : Axis) (s : Set Point) (w : Config k) (x : Point) (d : Axis) :
    linkAt (twist i s * w) x d =
      scalarCenterElement k ^ hit i s x d * linkAt w x d := by
  have e (b c : Block k) : component (b*c) d = component b d * component c d := by
    cases d <;> rfl
  have h1 (d : Axis) : component (1 : Block k) d = 1 := by cases d <;> rfl
  unfold linkAt
  rw [read_mul,e]
  by_cases a : x ∈ s <;> by_cases b : d = i <;>
    simp only [twist,read_assemble,generator,component_of,hit,a,b,h1,
      and_true,and_false,↓reduceIte,zpow_one,zpow_zero]

private theorem central (g : Color k) : Commute (scalarCenterElement k) g := by
  apply Subtype.ext
  change (rootOfUnity k • (1 : Matrix (Fin k) (Fin k) ℂ)) * g.val =
    g.val * (rootOfUnity k • (1 : Matrix (Fin k) (Fin k) ℂ))
  rw [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]

theorem eval_twist (i : Axis) (s : Set Point) (w : Config k) (l : Letter) :
    l.eval (twist i s * w) = scalarCenterElement k ^ crossing i s l * l.eval w := by
  have e (v : Config k) :
      l.eval v = if l.positive then linkAt v l.site l.direction else
        (linkAt v l.site l.direction)⁻¹ := by
    rcases l with ⟨x,_|j,c⟩ <;> rfl
  rw [e,e,link_twist,crossing]
  split
  · rfl
  · rw [mul_inv_rev,zpow_neg]
    exact ((central _).zpow_left _).inv_left.symm.eq

theorem transport_twist (i : Axis) (s : Set Point) (w : Config k) (ls : List Letter) :
    transport ls (twist i s * w) = scalarCenterElement k ^ flux i s ls * transport ls w := by
  induction ls with
  | nil => simp [transport,flux]
  | cons l ls ih =>
    have e : flux i s (l :: ls) = crossing i s l + flux i s ls := by simp [flux]
    rw [transport,transport,eval_twist,ih,e,zpow_add]
    simp only [mul_assoc,((central (l.eval w)).zpow_left (flux i s ls)).symm.left_comm]

private theorem trace_power (g : Color k) (m : ℤ) :
    (scalarCenterElement k ^ m * g).val.trace = rootOfUnity k ^ m * g.val.trace := by
  have hn : rootOfUnity k ≠ 0 := Complex.exp_ne_zero _
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add,zpow_one,(central _).symm.eq,mul_assoc,
      trace_scalarCenter_mul,ih,zpow_add₀ hn,zpow_one]
    ring
  | pred n ih =>
    apply mul_left_cancel₀ hn
    have hz : (1 : ℤ) + (-↑n - 1) = -↑n := by omega
    have e := zpow_add (scalarCenterElement k) 1 (-↑n - 1)
    have f := zpow_add₀ hn 1 (-↑n - 1)
    rw [hz,zpow_one] at e f
    rw [← trace_scalarCenter_mul,← mul_assoc,← e,ih,← mul_assoc,← f]

theorem word_twist (i : Axis) (s : Set Point) (w : Config k) (ls : List Letter) :
    wilsonWord k ls (twist i s * w) = rootOfUnity k ^ flux i s ls * wilsonWord k ls w := by
  simp only [wilsonWord,ContinuousMap.coe_mk,transport_twist,trace_power,mul_div_assoc]

/-- A cell is labelled by the two integer coordinates of its lower corner. -/
abbrev Cell := ℤ × ℤ

def projection (i j : Axis) (x : Point) : Cell := (coordAt x i,coordAt x j)

def sheet (i j : Axis) (p : Cell) : Set Point :=
  {x | coordAt x i = p.1 ∧ coordAt x j ≤ p.2}

def square (x : Point) (i j : Axis) : List Letter :=
  [⟨x,i,true⟩,⟨x + basis i,j,true⟩,⟨x + basis j,i,false⟩,⟨x,j,false⟩]

theorem coord_add (x y : Point) (i : Axis) :
    coordAt (x+y) i = coordAt x i + coordAt y i := by cases i <;> rfl

theorem basis_ne_zero (i : Axis) : basis i ≠ 0 := by
  intro h
  have e := coord_basis i i
  rw [h,if_pos rfl] at e
  have hz : coordAt 0 i = 0 := by cases i <;> rfl
  omega

theorem square_flux (i d : Axis) (hd : d ≠ i) (s : Set Point) (x : Point) :
    flux i s (square x i d) = hit i s x i - hit i s (x + basis d) i := by
  simp [flux,square,crossing,hit,hd,sub_eq_add_neg]

/-- Even a plaquette far outside the chosen plane can only change the
charge at the projection of its base. -/
theorem square_misses (i j d : Axis) (hd : d ≠ i) (x : Point) (p : Cell)
    (hp : p ≠ projection i j x) :
    flux i (sheet i j p) (square x i d) = 0 := by
  rw [square_flux i d hd,sub_eq_zero]
  have e : x ∈ sheet i j p ↔ x + basis d ∈ sheet i j p := by
    simp only [sheet,Set.mem_setOf_eq,coord_add,coord_basis,Ne.symm hd,↓reduceIte,add_zero]
    simp only [projection,ne_eq,Prod.ext_iff] at hp
    split <;> omega
  by_cases h : x ∈ sheet i j p
  · simp [hit,h,e.mp h]
  · simp [hit,h,mt e.mpr h]

theorem square_score (w : Config k) (x : Point) (i d : Axis) (hd : d ≠ i) :
    faceScore w x i d = (wilsonWord k (square x i d) w).re := by
  have e (l : Letter) :
      l.eval w = if l.positive then linkAt w l.site l.direction else
        (linkAt w l.site l.direction)⁻¹ := by
    rcases l with ⟨y,_|j,c⟩ <;> rfl
  simp only [faceScore,if_neg (Ne.symm hd),traceProbe,fundamentalObservable,
    wilsonWord,ContinuousMap.coe_mk,square,transport,e,Bool.false_eq_true,↓reduceIte,
    mul_one,mul_assoc]
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]

end Center
end YangMills.OS.SpatialGraph.Thermo
