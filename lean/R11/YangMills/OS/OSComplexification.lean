import Mathlib

/-!
# Complexifying a real Hilbert transfer

Use the Euclidean product of two real copies with the usual complex scalar
action. Both the norm bound and injectivity pass to the complex operator.
-/

noncomputable section
namespace YangMills.OS
open scoped InnerProductSpace ComplexConjugate

/-- A separate type keeps the rotation action local to the complexification. -/
def ComplexPair (H : Type*) := WithLp 2 (H × H)

namespace ComplexPair
variable {H : Type*}

def mk (x y : H) : ComplexPair H := WithLp.toLp 2 (x,y)
def re (x : ComplexPair H) : H := WithLp.fst x
def im (x : ComplexPair H) : H := WithLp.snd x

@[ext] theorem ext {x y : ComplexPair H} (hr : x.re = y.re) (hi : x.im = y.im) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext hr hi)

@[simp] theorem re_mk (x y : H) : (mk x y).re = x := rfl
@[simp] theorem im_mk (x y : H) : (mk x y).im = y := rfl

variable [NormedAddCommGroup H]

instance : NormedAddCommGroup (ComplexPair H) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (H × H)))

instance [CompleteSpace H] : CompleteSpace (ComplexPair H) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (H × H)))

theorem norm_sq (x : ComplexPair H) : ‖x‖^2 = ‖x.re‖^2 + ‖x.im‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 x

@[simp] theorem re_zero : (0 : ComplexPair H).re = 0 := rfl
@[simp] theorem im_zero : (0 : ComplexPair H).im = 0 := rfl
@[simp] theorem re_add (x y : ComplexPair H) : (x+y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : ComplexPair H) : (x+y).im = x.im + y.im := rfl

variable [InnerProductSpace ℝ H]

instance : SMul ℂ (ComplexPair H) where
  smul c x := mk (c.re • x.re - c.im • x.im) (c.im • x.re + c.re • x.im)

@[simp] theorem re_smul (c : ℂ) (x : ComplexPair H) :
    (c • x).re = c.re • x.re - c.im • x.im := rfl

@[simp] theorem im_smul (c : ℂ) (x : ComplexPair H) :
    (c • x).im = c.im • x.re + c.re • x.im := rfl

instance : Module ℂ (ComplexPair H) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by
    ext <;> simp only [re_smul, im_smul, Complex.mul_re, Complex.mul_im] <;> module
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp only [re_add, im_add, re_smul, im_smul] <;> module
  add_smul a b x := by
    ext <;> simp only [re_add, im_add, re_smul, im_smul, Complex.add_re, Complex.add_im] <;> module
  zero_smul x := by ext <;> simp

instance : NormedSpace ℂ (ComplexPair H) where
  norm_smul_le c x := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sq, re_smul, im_smul, norm_sub_sq_real, norm_add_sq_real, mul_pow,
      norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    exact le_of_eq (by ring)

instance : InnerProductSpace ℂ (ComplexPair H) where
  inner x y := ⟨⟪x.re,y.re⟫_ℝ + ⟪x.im,y.im⟫_ℝ, ⟪x.re,y.im⟫_ℝ - ⟪x.im,y.re⟫_ℝ⟩
  norm_sq_eq_re_inner x := by
    change ‖x‖^2 = ⟪x.re,x.re⟫_ℝ + ⟪x.im,x.im⟫_ℝ
    rw [norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  conj_inner_symm x y := by
    apply Complex.ext
    · simp [real_inner_comm]
    · simp [real_inner_comm]
  add_left x y z := by
    apply Complex.ext <;> simp only [re_add, im_add, inner_add_left, Complex.add_re,
      Complex.add_im] <;> ring
  smul_left x y c := by
    apply Complex.ext <;> simp only [re_smul, im_smul, inner_add_left, inner_sub_left,
      real_inner_smul_left, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im] <;> ring

theorem inner_eq (x y : ComplexPair H) :
    ⟪x,y⟫_ℂ = Complex.mk (⟪x.re,y.re⟫_ℝ + ⟪x.im,y.im⟫_ℝ)
      (⟪x.re,y.im⟫_ℝ - ⟪x.im,y.re⟫_ℝ) := rfl

def liftLin (T : H →L[ℝ] H) : ComplexPair H →ₗ[ℂ] ComplexPair H where
  toFun x := mk (T x.re) (T x.im)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

theorem lift_bound (T : H →L[ℝ] H) (x : ComplexPair H) :
    ‖liftLin T x‖ ≤ ‖T‖ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq, mul_pow, norm_sq, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x.re) _)
    (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x.im) _)

def lift (T : H →L[ℝ] H) : ComplexPair H →L[ℂ] ComplexPair H :=
  (liftLin T).mkContinuous ‖T‖ (lift_bound T)

theorem lift_apply (T : H →L[ℝ] H) (x : ComplexPair H) :
    lift T x = mk (T x.re) (T x.im) := rfl

theorem norm_lift_le (T : H →L[ℝ] H) : ‖lift T‖ ≤ ‖T‖ :=
  (lift T).opNorm_le_bound (norm_nonneg _) (lift_bound T)

theorem lift_injective {T : H →L[ℝ] H} (h : Function.Injective T) :
    Function.Injective (lift T) := fun _ _ he =>
  ext (h (congrArg re he)) (h (congrArg im he))

theorem lift_nonneg {T : H →L[ℝ] H} (h : T.IsPositive) : 0 ≤ lift T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  obtain ⟨hs,hp⟩ := (ContinuousLinearMap.isPositive_iff _).mp h
  have he (x y : H) : ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ := hs x y
  constructor
  · intro x y
    change ⟪lift T x, y⟫_ℂ = ⟪x, lift T y⟫_ℂ
    simp only [inner_eq, lift_apply, re_mk, im_mk, he]
  · intro x
    exact add_nonneg (hp x.re) (hp x.im)

end ComplexPair
end YangMills.OS
