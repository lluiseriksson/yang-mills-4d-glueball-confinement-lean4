import YangMills.OS.WilsonTorusOS

/-!
# The two time directions of a lattice link field

The second component of a field at t runs from t to t+1. A half contains
the spatial boundary slice and all the outgoing layers. On the past side
one must invert the time links and offset their indices by one.
-/

noncomputable section
namespace YangMills.OS.TwoSided

abbrev Half (X A : Type) := X × (ℕ → A × X)

variable {X A : Type}

def future (w : World X A) : Half X A :=
  (w.1 0, fun i => (w.2 i, w.1 (i+1)))

def past [Inv A] (w : World X A) : Half X A :=
  (w.1 0, fun i => ((w.2 (-((i : ℤ)+1)))⁻¹, w.1 (-((i : ℤ)+1))))

def prepend (z : A × X) (v : ℕ → A × X) : ℕ → A × X := fun i => Nat.casesOn i z v

def next (p : Half X A) : Half X A := ((p.2 0).2,fun i => p.2 (i+1))

def glue [Inv A] (x : X) (u v : ℕ → A × X) : World X A :=
  ((fun | .ofNat 0 => x | .ofNat (i+1) => (v i).2 | .negSucc i => (u i).2),
    (fun | .ofNat i => (v i).1 | .negSucc i => (u i).1⁻¹))

theorem future_glue [Inv A] (x : X) (u v : ℕ → A × X) :
    future (glue x u v) = (x,v) := rfl

theorem past_glue [InvolutiveInv A] (x : X) (u v : ℕ → A × X) :
    past (glue x u v) = (x,u) := by
  change (x,fun i => (((u i).1⁻¹)⁻¹,(u i).2)) = _
  simp

theorem move_glue [InvolutiveInv A] (x y : X) (a : A) (u v : ℕ → A × X) :
    move 1 (glue x u (prepend (a,y) v)) = glue y (prepend (a⁻¹,x) u) v := by
  apply Prod.ext <;> funext t <;> cases t with
  | ofNat i => cases i <;> rfl
  | negSucc i =>
    cases i
    · first | rfl | exact (inv_inv a).symm
    · rfl

theorem future_move (w : World X A) : future (move 1 w) = next (future w) := by
  simp [future,move,next]

variable [TopologicalSpace X] [TopologicalSpace A]

@[fun_prop] theorem continuous_future : Continuous (future (X := X) (A := A)) := by
  unfold future
  fun_prop

@[fun_prop] theorem continuous_past [Inv A] [ContinuousInv A] :
    Continuous (past (X := X) (A := A)) := by
  unfold past
  fun_prop

@[fun_prop] theorem continuous_next : Continuous (next (X := X) (A := A)) := by
  unfold next
  fun_prop

theorem continuous_glue {B : Type} [TopologicalSpace B] [Inv A] [ContinuousInv A]
    {x : B → X} {u v : B → ℕ → A × X} (hx : Continuous x) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun b => glue (x b) (u b) (v b)) := by
  apply Continuous.prodMk
  · apply continuous_pi
    rintro (_|i)
    · rename_i i
      cases i with
      | zero => exact hx
      | succ i => exact (continuous_apply i |>.comp hv).snd
    · exact (continuous_apply i |>.comp hu).snd
  · apply continuous_pi
    rintro (i|i)
    · exact (continuous_apply i |>.comp hv).fst
    · exact (continuous_apply i |>.comp hu).fst.inv

def pad [One A] [One X] {m : ℕ} (u : Fin m → A × X) (i : ℕ) :=
  if h : i < m then u ⟨i,h⟩ else 1

@[fun_prop] theorem continuous_pad [One A] [One X] (m : ℕ) :
    Continuous (pad (A := A) (X := X) (m := m)) := by
  apply continuous_pi
  intro i
  by_cases h : i < m
  · simpa only [pad,dif_pos h] using (continuous_apply (A := fun _ : Fin m => A × X) ⟨i,h⟩)
  · simp [pad,h,continuous_const]

omit [TopologicalSpace X] [TopologicalSpace A] in
theorem pad_cons [One A] [One X] {m : ℕ} (z : A × X) (u : Fin m → A × X) :
    pad (Fin.cons z u) = prepend z (pad u) := by
  funext i
  cases i with
  | zero => simp [pad,prepend]
  | succ i =>
    change pad _ (i+1) = pad u i
    by_cases h : i < m
    · rw [pad,dif_pos (Nat.succ_lt_succ h),pad,dif_pos h]
      rfl
    · simp [pad,h]

end YangMills.OS.TwoSided
