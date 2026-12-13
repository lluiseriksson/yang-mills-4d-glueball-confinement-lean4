import YangMills.OS.WilsonLocalGram
import YangMills.OS.WilsonBoundaryTests

/-!
# Inserting a fixed spatial monomial

The constants in the quadratic form comparison are independent of the
spatial period, even if some of the specified edges coincide modulo N.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable {k N : ℕ} [NeZero k] [NeZero N] {β : ℝ} (hb : 0 < β)

theorem inc_mul (u : C(Space k,ℝ)) (f : C((torus 3 N).Links k,ℝ)) :
    ‖inc ((torus 3 N).μ k) (f * onSlice N u)‖^2 ≤
      ‖u‖^2 * ‖inc ((torus 3 N).μ k) f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (inc _ f),inner_inc,inner_inc,← integral_const_mul]
  refine integral_mono (test_integrable (by fun_prop)) (test_integrable (by fun_prop)) ?_
  intro x
  have h : |onSlice N u x| ≤ ‖u‖ := u.norm_coe_le_norm _
  dsimp only [ContinuousMap.mul_apply]
  rw [← sq,mul_pow,← sq,mul_comm (f x ^ 2)]
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2) (sq_nonneg _)

theorem quad_monomial (u : C(Space k,ℝ)) (hu : u ∈ Submonoid.closure (Set.range coord))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (f : C((torus 3 N).Links k,ℝ)),
      (torus 3 N).quad hb (f * onSlice N u) ≤
        ε * ‖inc ((torus 3 N).μ k) f‖^2 + C * (torus 3 N).quad hb f := by
  induction hu using Submonoid.closure_induction_left generalizing ε with
  | one =>
    refine ⟨1,one_pos,fun N _ f => ?_⟩
    rw [show onSlice N (1 : C(Space k,ℝ)) = 1 from rfl,mul_one,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  | mul_left x hx y _ ih =>
    obtain ⟨⟨e,p⟩,rfl⟩ := hx
    let δ := ε / 2 / (‖y‖^2+1)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨C,hC,hc⟩ := quad_entry hb p hd
    obtain ⟨D,hD,h⟩ := ih (show 0 < ε / 2 / C by positivity)
    refine ⟨C*D,mul_pos hC hD,fun N _ f => ?_⟩
    let G := torus 3 N
    rw [show onSlice N (coord (e,p)*y) = G.coordLink (reduceEdge N e,p) * onSlice N y
      from rfl,mul_comm (G.coordLink _),← mul_assoc]
    refine (hc G _ _).trans ?_
    have h₁ : δ * ‖y‖^2 ≤ ε/2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have h₂ : C * (ε/2/C) = ε/2 := mul_div_cancel₀ _ hC.ne'
    refine (add_le_add (mul_le_mul_of_nonneg_left (inc_mul y f) hd.le)
      (mul_le_mul_of_nonneg_left (h N f) hC.le)).trans ?_
    rw [mul_add C,← mul_assoc C, h₂,← mul_assoc δ,← mul_assoc C D]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖inc (G.μ k) f‖)]

end YangMills.OS.SpatialGraph.Thermo
