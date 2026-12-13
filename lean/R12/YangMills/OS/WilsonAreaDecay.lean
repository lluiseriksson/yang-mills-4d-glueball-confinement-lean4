import YangMills.OS.WilsonCharge
import YangMills.OS.WilsonLinkTilt
import YangMills.OS.WilsonTiltSeries

/-!
# An area estimate by induction on center charges

Keep all moments of a local tilt in the induction. Positive powers
reduce to one lower power on inserting a plaquette. To bound the zeroth
moment, detect a charged link and use the exact vanishing of the tilted
mean there.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo

open MeasureTheory TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

def areaFactor (β : ℝ) := 6 * β / Real.log 2

/-- A lower bound on the decay exponent per lattice plaquette. -/
def stringTensionBound (β : ℝ) := -Real.log (areaFactor β)

variable {β : ℝ}

theorem areaFactor_pos (hb : 0 < β) : 0 < areaFactor β :=
  div_pos (by positivity) (Real.log_pos (by norm_num))

theorem areaFactor_le (hw : β ≤ Real.log (393/392) / 4) :
    areaFactor β ≤ 1 / 180 := by
  rw [areaFactor,div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 393/392),Real.log_two_gt_d9]

theorem stringTension_lower (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    5 ≤ stringTensionBound β := by
  have h := Real.log_le_log (areaFactor_pos hb) (areaFactor_le hw)
  rw [one_div,Real.log_inv] at h
  have e : (5 : ℝ) ≤ Real.log 180 := by
    rw [Real.le_log_iff_exp_le (by norm_num),
      show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5).trans (by norm_num)
  exact e.trans (neg_le_neg_iff.mp (by simpa [stringTensionBound] using h))

theorem stringTension_pos (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < stringTensionBound β := lt_of_lt_of_le (by norm_num) (stringTension_lower hb hw)

namespace Center

variable {k : ℕ} [NeZero k] {μ : ProbabilityMeasure (Config k)} {i j : Axis}
  {F H : Config k → ℂ} {S : Finset Cell} {n : ℕ} {R : ℝ}

private theorem intC {G : Config k → ℂ} (hg : Continuous G) :
    Integrable G (μ : Measure _) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- It suffices to bound the two complex orientations of a real insertion. -/
private theorem real_insertion {W : Config k → ℂ} (hh : Continuous H) (hw : Continuous W)
    (h : ‖meanℂ μ (fun w => H w * W w)‖ ≤ R)
    (h' : ‖meanℂ μ (fun w => H w * starRingEnd ℂ (W w))‖ ≤ R) :
    ‖meanℂ μ (fun w => H w * ((W w).re : ℂ))‖ ≤ R := by
  have e : (2 : ℂ) * meanℂ μ (fun w => H w * ((W w).re : ℂ)) =
      meanℂ μ (fun w => H w * W w) + meanℂ μ (fun w => H w * starRingEnd ℂ (W w)) := by
    refine (integral_const_mul (μ := (μ : Measure _)) (2 : ℂ)
      (fun w => H w * ((W w).re : ℂ))).symm.trans ?_
    refine Eq.trans ?_ (integral_add
      (intC (μ := μ) (G := fun w => H w * W w) (hh.mul hw))
      (intC (G := fun w => H w * starRingEnd ℂ (W w)) (hh.mul hw.star)))
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    dsimp only
    rw [← mul_add,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have he := (norm_add_le _ _).trans (add_le_add h h')
  rw [← e,norm_mul,Complex.norm_ofNat] at he
  linarith

private theorem face_moment (hh : Continuous H) (hf : Charged i j S F)
    (hs : n + 1 ≤ S.card)
    (ih : ∀ {U : Finset Cell} {G : Config k → ℂ}, n ≤ U.card → Charged i j U G →
      ‖meanℂ μ (fun w => H w * G w)‖ ≤ R)
    (y : Point) {d : Axis} (hd : d ≠ i) :
    ‖meanℂ μ (fun w => H w * F w * (faceScore w y i d : ℂ))‖ ≤ R := by
  have hu : n ≤ (S.erase (projection i j y)).card :=
    le_trans (by omega : n ≤ S.card - 1) pred_card_le_card_erase
  obtain ⟨hp,hm⟩ := hf.face y hd
  simp_rw [square_score _ _ _ _ hd]
  apply real_insertion (hh.mul hf.cont) (wilsonWord k (square y i d)).continuous
  · simpa only [Pi.mul_apply,mul_assoc] using ih hu hp
  · simpa only [Pi.mul_apply,mul_assoc] using ih hu hm

theorem incident_moment (hh : Continuous H) (hf : Charged i j S F)
    (hs : n + 1 ≤ S.card)
    (ih : ∀ {U : Finset Cell} {G : Config k → ℂ}, n ≤ U.card → Charged i j U G →
      ‖meanℂ μ (fun w => H w * G w)‖ ≤ R)
    (z : Point) :
    ‖meanℂ μ (fun w => H w * F w * (incidentAction i z w : ℂ))‖ ≤ 6 * R := by
  let f (y : Point) (d : Axis) (w : Config k) := H w * F w * (faceScore w y i d : ℂ)
  have hc (y : Point) (d : Axis) (hd : d ∈ transverse i) : Continuous (f y d) := by
    unfold f
    simp_rw [square_score _ _ i d (mem_transverse.mp hd)]
    have := hf.cont
    fun_prop
  have e (w : Config k) : H w * F w * (incidentAction i z w : ℂ) =
      ∑ d ∈ transverse i, (f z d w + f (z - basis d) d w) := by
    simp [incidentAction,f,Complex.ofReal_sum,mul_sum,mul_add]
  simp_rw [e,meanℂ]
  rw [integral_finset_sum (transverse i)
    (f := fun d w => f z d w + f (z - basis d) d w)
    (fun d hd => intC ((hc z d hd).add (hc (z - basis d) d hd)))]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g := fun _ => R+R) ?_) ?_)
  · intro d hd
    rw [integral_add (intC (hc z d hd)) (intC (hc (z - basis d) d hd))]
    exact (norm_add_le _ _).trans (add_le_add
      (face_moment hh hf hs ih _ (mem_transverse.mp hd))
      (face_moment hh hf hs ih _ (mem_transverse.mp hd)))
  · simp only [sum_const,card_transverse,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem tilt_bound (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (i : Axis) (z : Point) (w : Config k) : ‖tilt β i z w‖ ≤ Real.log 2 := by
  rw [tilt,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos hb]
  have h := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (areaFactor_le hw)
  exact (mul_le_mul_of_nonneg_left (incident_bound i z w) hb.le).trans (by linarith)

theorem charge_moments (h : LocalLaw β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (i j : Axis) (n : ℕ)
    {S : Finset Cell} {F : Config k → ℂ} (hs : n ≤ S.card) (hf : Charged i j S F)
    (z : Point) (m : ℕ) :
    ‖meanℂ μ (fun w => tilt β i z w ^ m * F w)‖ ≤ Real.log 2 ^ m * areaFactor β ^ n := by
  induction n generalizing S F z m with
  | zero =>
    rw [pow_zero,mul_one]
    refine (norm_integral_le_of_norm_le_const (μ := (μ : Measure _))
      (f := fun w => tilt β i z w ^ m * F w) (C := Real.log 2 ^ m) ?_).trans_eq (by simp)
    refine Filter.Eventually.of_forall fun w => ?_
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hf.bound w)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (tilt_bound hb hw i z w) m)
  | succ n ih =>
    have step (x : Point) (r : ℕ) :
        ‖meanℂ μ (fun w => tilt β i x w ^ (r+1) * F w)‖ ≤
          Real.log 2 ^ (r+1) * areaFactor β ^ (n+1) := by
      let H (w : Config k) := tilt β i x w ^ r
      have hi := incident_moment (H := H) (μ := μ) (R := Real.log 2 ^ r * areaFactor β ^ n)
        (by unfold H; fun_prop) hf hs (fun hu hg => ih hu hg x r) x
      have e (w : Config k) : tilt β i x w ^ (r+1) * F w =
          (-(β : ℂ)) * (H w * F w * (incidentAction i x w : ℂ)) := by
        unfold H tilt
        push_cast
        ring
      simp_rw [e]
      have he := integral_const_mul (μ := (μ : Measure _)) (-(β : ℂ))
        (fun w => H w * F w * (incidentAction i x w : ℂ))
      refine le_trans (le_of_eq (congrArg norm he)) ?_
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
      refine (mul_le_mul_of_nonneg_left hi hb.le).trans_eq ?_
      have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [pow_succ,pow_succ,areaFactor]
      field_simp
    cases m with
    | succ r => exact step z r
    | zero =>
      simp only [pow_zero,one_mul]
      by_cases hn : ∀ w, F w = 0
      · simp only [meanℂ,hn,integral_zero,norm_zero]
        exact pow_nonneg (areaFactor_pos hb).le _
      push Not at hn
      obtain ⟨w,hw'⟩ := hn
      obtain ⟨x,c,hc,he⟩ := hf.detect hk (card_pos.mp (by omega)) hw'
      refine tilt_series (X := Config k) (ν := (μ : Measure (Config k))) (R := areaFactor β ^ (n+1))
        hf.cont (continuous_tilt β i x) hf.bound
        (tilt_bound hb hw i x) ?_ ?_
      · exact tilt_zero h hf.cont hc he
      rintro (_|r) hr
      · omega
      · exact step x r

theorem charge_decay (h : LocalLaw β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (hf : Charged i j S F) :
    ‖meanℂ μ F‖ ≤ areaFactor β ^ S.card := by
  simpa only [pow_zero,one_mul] using charge_moments h hk hb hw i j S.card le_rfl hf 0 0

end Center
end YangMills.OS.SpatialGraph.Thermo
