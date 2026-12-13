import YangMills.OS.WilsonPeriodicDLR

/-!
# Permuting all four Wilson axes

Use the direction convention of `Letter`. At each base the action is
half the sum over ordered distinct axes. Thus it transforms as a scalar
even when a permutation exchanges a spatial direction with time.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided Finset WilsonCylinder
set_option synthInstance.maxSize 4096

abbrev Axis := Option (Fin 3)

def coordAt (x : Point) : Axis → ℤ
  | none => x.2
  | some i => x.1 i

def fromCoords (f : Axis → ℤ) : Point := (fun i => f (some i), f none)

@[simp] theorem coord_from (f : Axis → ℤ) (i : Axis) : coordAt (fromCoords f) i = f i := by
  cases i <;> rfl

theorem point_ext {x y : Point} (h : ∀ i, coordAt x i = coordAt y i) : x = y :=
  congrArg fromCoords (funext h)

def basis : Axis → Point
  | none => up
  | some i => (unitDir i,0)

theorem coord_basis (i j : Axis) : coordAt (basis i) j = if j = i then 1 else 0 := by
  cases i <;> cases j <;> simp [coordAt,basis,up,unitDir,Pi.single_apply]

def permutePoint (p : Equiv.Perm Axis) : Point ≃+ Point where
  toFun x := fromCoords (fun i => coordAt x (p.symm i))
  invFun x := fromCoords (fun i => coordAt x (p i))
  left_inv x := point_ext fun i => by simp
  right_inv x := point_ext fun i => by simp
  map_add' x y := point_ext fun i => by
    have e (x y : Point) (j : Axis) : coordAt (x+y) j = coordAt x j + coordAt y j := by
      cases j <;> rfl
    simp only [e,coord_from]

@[simp] theorem coord_permute (p : Equiv.Perm Axis) (x : Point) (i : Axis) :
    coordAt (permutePoint p x) i = coordAt x (p.symm i) := coord_from _ _

@[simp] theorem permute_basis (p : Equiv.Perm Axis) (i : Axis) :
    permutePoint p (basis i) = basis (p i) := by
  apply point_ext
  intro j
  simp [coord_basis,Equiv.symm_apply_eq]

theorem steps_axis : steps = Insert.insert 0 (univ.image basis) := by
  ext x
  simp [steps,spatialSteps,Option.exists,basis,or_left_comm,show ((0 : Lattice 3),(0 : ℤ)) = (0 : Point) by rfl,show up = x ↔ x = up from eq_comm]

theorem permute_roots (p : Equiv.Perm Axis) (x : Point) :
    (roots x).image (permutePoint p) = roots (permutePoint p x) := by
  have e : steps.image (permutePoint p) = steps := by
    rw [steps_axis,image_insert,map_zero,image_image]
    simp only [Function.comp_def,permute_basis]
    change Insert.insert 0 (univ.image (basis ∘ p)) = _
    rw [← image_image,image_univ_equiv]
  rw [roots,roots]
  conv_rhs => rw [← e]
  simp [image_image,Function.comp_def]

variable {k : ℕ}

def component (b : Block k) : Axis → Color k
  | none => b.2
  | some i => b.1 i

def blockOf (f : Axis → Color k) : Block k := (fun i => f (some i), f none)

@[simp] theorem component_of (f : Axis → Color k) (i : Axis) :
    component (blockOf f) i = f i := by cases i <;> rfl

def linkAt (w : Config k) (x : Point) := component (read w x)

theorem links_ext {v w : Config k} (h : ∀ x i, linkAt v x i = linkAt w x i) : v = w :=
  read_ext fun x => congrArg blockOf (funext (h x))

@[fun_prop] theorem continuous_linkAt (x : Point) (i : Axis) :
    Continuous (fun w : Config k => linkAt w x i) := by
  cases i with
  | none => exact (continuous_read x).snd
  | some j => exact (continuous_apply j).comp (continuous_read x).fst

/-- Pull a field back by the coordinate permutation sending i to p i. -/
def permuteField (p : Equiv.Perm Axis) (w : Config k) : Config k :=
  assemble fun x => blockOf fun i => linkAt w (permutePoint p x) (p i)

@[simp] theorem link_permute (p : Equiv.Perm Axis) (w : Config k) (x : Point) (i : Axis) :
    linkAt (permuteField p w) x i = linkAt w (permutePoint p x) (p i) := by cases i <;> rfl

@[fun_prop] theorem continuous_permuteField (p : Equiv.Perm Axis) :
    Continuous (permuteField (k := k) p) := by
  unfold permuteField blockOf
  fun_prop

theorem permute_pin (p : Equiv.Perm Axis) (w : Config k) (x : Point) (b : Block k) :
    pin x b * permuteField p w =
      permuteField p (pin (permutePoint p x) (blockOf (component b ∘ p.symm)) * w) := by
  have e (z y : Point) (u : Block k) (v : Config k) (j : Axis) :
      linkAt (pin z u * v) y j = (if y = z then component u j else 1) * linkAt v y j := by
    unfold linkAt
    rw [read_mul,read_pin]
    by_cases h : y = z <;> cases j <;> simp [component,h]
  apply links_ext
  intro y j
  simp only [link_permute,e,EmbeddingLike.apply_eq_iff_eq,component_of,Function.comp_apply,
    Equiv.symm_apply_apply]

variable [NeZero k]

private theorem trace_inv (g : Color k) : traceProbe k g⁻¹ = traceProbe k g := by
  have h : fundamentalObservable k (1 * g⁻¹) = fundamentalObservable k (g * 1⁻¹) := by
    rw [← entry_dot, ← entry_dot]
    simp_rw [mul_comm (entry _ 1)]
  simpa [traceProbe] using congrArg (fun r : ℝ => r / k) h

def faceScore (w : Config k) (x : Point) (i j : Axis) :=
  if i = j then (0 : ℝ) else
    traceProbe k (linkAt w x i * linkAt w (x + basis i) j *
      (linkAt w (x + basis j) i)⁻¹ * (linkAt w x j)⁻¹)

theorem faceScore_symm (w : Config k) (x : Point) (i j : Axis) :
    faceScore w x i j = faceScore w x j i := by
  by_cases h : i = j
  · rw [h]
  rw [faceScore,if_neg h,faceScore,if_neg (Ne.symm h),← trace_inv]
  simp only [mul_inv_rev,inv_inv,mul_assoc]

private theorem double_plane (f : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ p : Plane, f p.val.1 p.val.2 := by
  let g (i j : Fin 3) := if i < j then f i j else 0
  have e (i j) : f i j = g i j + g j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [g,h,h.not_gt]
    · simp [g,hd]
    · simp [g,h,h.not_gt,hs i j]
  have s : ∑ i, ∑ j, g i j = ∑ p : Plane, f p.val.1 p.val.2 := by
    rw [← Fintype.sum_prod_type (fun x : Fin 3 × Fin 3 => g x.1 x.2)]
    unfold g
    rw [← sum_filter]
    exact sum_subtype (p := fun x : Fin 3 × Fin 3 => x.1 < x.2) _ (fun x => by simp) (fun x => f x.1 x.2)
  calc
    _ = ∑ i, ∑ j, (g i j + g j i) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j
    _ = _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => g j i),s,two_mul]

theorem twice_action (w : Config k) (x : Point) :
    2 * action x w = ∑ i, ∑ j, faceScore w x i j := by
  have sp := double_plane (fun i j => faceScore w x (some i) (some j))
    (fun _ _ => faceScore_symm _ _ _ _) (fun i => by simp [faceScore])
  have e (p : Plane) :
      faceScore w x (some p.val.1) (some p.val.2) =
      traceProbe k ((read w x).1 p.val.1 * ((read w (x+(unitDir p.val.1,0))).1 p.val.2 *
        (((read w (x+(unitDir p.val.2,0))).1 p.val.1)⁻¹ * (((read w x).1 p.val.2)⁻¹ * 1)))) := by
    simp [faceScore,p.property.ne,linkAt,component,basis,mul_assoc]
  simp only [Fintype.sum_option,sum_add_distrib,sp,e,
    faceScore_symm w x none (some _),show faceScore w x none none = 0 by simp [faceScore]]
  simp only [action,bundle,spatialPart,timePart,faceScore,reduceCtorEq,↓reduceIte,
    linkAt,component,basis]
  ring

theorem action_permute (p : Equiv.Perm Axis) (w : Config k) (x : Point) :
    action x (permuteField p w) = action (permutePoint p x) w := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [twice_action,twice_action]
  refine Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv p _ _ fun j => ?_
  simp only [faceScore,link_permute,map_add,permute_basis,Equiv.apply_eq_iff_eq]

theorem energy_permute (p : Equiv.Perm Axis) (w : Config k) (x : Point) :
    energy (roots x) (permuteField p w) = energy (roots (permutePoint p x)) w := by
  rw [← permute_roots,energy,energy,sum_image (permutePoint p).injective.injOn]
  exact sum_congr rfl fun _ _ => action_permute _ _ _

variable {β : ℝ} {μ : ProbabilityMeasure (Config k)}

theorem LocalLaw.permute (h : LocalLaw β μ) (p : Equiv.Perm Axis) :
    LocalLaw β (μ.map (continuous_permuteField p).measurable.aemeasurable) := by
  intro x b F hf
  rw [expect_map μ (continuous_permuteField p) (by fun_prop),
    expect_map μ (continuous_permuteField p) (F := fun v =>
      Real.exp (-(β * energy (roots x) v)) * F v) (by fun_prop)]
  simp only [permute_pin,energy_permute]
  exact h (permutePoint p x) (blockOf (component b ∘ p.symm))
    (fun w => F (permuteField p w)) (by fun_prop)

theorem DLR.permutation (h : DLR β μ) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (p : Equiv.Perm Axis) :
    MeasurePreserving (permuteField p) (μ : Measure (Config k)) (μ : Measure (Config k)) :=
  ⟨(continuous_permuteField p).measurable,
    congrArg Subtype.val ((h.localLaw.permute p).unique h.localLaw hb hw)⟩

end YangMills.OS.SpatialGraph.Thermo
