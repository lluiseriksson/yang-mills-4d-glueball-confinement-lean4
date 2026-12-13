import YangMills.OS.WilsonTemporalConvexity

/-!
# The mass seen by a reflected correlation

Use the logarithm relative to the zero-time variance. This makes
the cost vanish at the origin and retains the exact prefactor.
-/

noncomputable section
namespace YangMills.OS
open Filter Topology SpatialGraph.Thermo

def correlationCost (u : ℕ → ℝ) (n : ℕ) := Real.log (u 0) - Real.log (u n)

def correlationMass (u : ℕ → ℝ) :=
  liminf (fun n : ℕ => correlationCost u n / n) atTop

def effectiveMass (u : ℕ → ℝ) (n : ℕ) := -Real.log (u (n+1) / u n)

structure ReflectedDecay (u : ℕ → ℝ) (q : ℝ) : Prop where
  pos : ∀ n, 0 < u n
  reflected : ∀ n, HankelPositive (fun t => u (t+n))
  base : 0 < q
  bound : ∀ n, u n ≤ u 0 * q ^ n

namespace ReflectedDecay
variable {u : ℕ → ℝ} {q : ℝ} (h : ReflectedDecay u q)
include h

theorem midpoint (t d : ℕ) : u (t+d)^2 ≤ u t * u (t+d+d) := by
  simpa only [zero_add,Nat.add_comm d t,show d+d+t = t+d+d by omega] using
    ((h.reflected t).midpoint d).1

theorem ratio_monotone : Monotone (fun n => u (n+1) / u n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [div_le_div_iff₀ (h.pos n) (h.pos (n+1)),← sq,mul_comm _ (u n)]
  exact h.midpoint n 1

theorem cost : ConcaveCost (correlationCost u) (-Real.log q) := by
  refine ⟨sub_self _,fun n => ?_,fun n => ?_⟩
  · have hlog := Real.log_le_log (pow_pos (h.pos (n+1)) 2) (h.midpoint n 1)
    rw [Real.log_pow,Real.log_mul (h.pos n).ne' (h.pos (n+2)).ne',Nat.cast_ofNat] at hlog
    unfold correlationCost
    linarith only [hlog]
  · have hlog := Real.log_le_log (h.pos n) (h.bound n)
    rw [Real.log_mul (h.pos 0).ne' (pow_pos h.base n).ne',Real.log_pow] at hlog
    unfold correlationCost
    linarith only [hlog]

theorem step (n : ℕ) :
    effectiveMass u n = correlationCost u (n+1) - correlationCost u n := by
  rw [effectiveMass,Real.log_div (h.pos _).ne' (h.pos _).ne']
  unfold correlationCost
  ring

theorem antitone : Antitone (effectiveMass u) := by
  intro i j hij
  rw [h.step,h.step]
  exact h.cost.differences hij

theorem bounds (n : ℕ) :
    -Real.log q ≤ correlationMass u ∧ correlationMass u ≤ effectiveMass u n ∧
      effectiveMass u n ≤ effectiveMass u 0 := by
  refine ⟨(h.cost.bounds 1 one_pos).1,?_,h.antitone (Nat.zero_le _)⟩
  rw [h.step]
  exact h.cost.step_ge n

theorem effective_limit : Tendsto (effectiveMass u) atTop (𝓝 (correlationMass u)) :=
  h.cost.difference_limit.congr' (Eventually.of_forall fun n => (h.step n).symm)

theorem ratio_limit : Tendsto (fun n => u (n+1) / u n) atTop
    (𝓝 (Real.exp (-correlationMass u))) := by
  refine h.effective_limit.neg.rexp.congr' (Eventually.of_forall fun n => ?_)
  rw [effectiveMass,neg_neg,Real.exp_log (div_pos (h.pos _) (h.pos _))]

theorem log_limit : Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (u n)) atTop
    (𝓝 (correlationMass u)) := by
  have ht : Tendsto (fun n : ℕ => Real.log (u 0) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := h.cost.average_limit.sub ht
  rw [sub_zero] at ha
  refine ha.congr' (Eventually.of_forall fun n => ?_)
  unfold correlationCost
  ring

/-- Two finite-time envelopes, both with the exact variance. -/
theorem envelope (n : ℕ) :
    u 0 * Real.exp (-effectiveMass u 0) ^ n ≤ u n ∧
      u n ≤ u 0 * Real.exp (-correlationMass u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : u n * Real.exp (-effectiveMass u n) = u (n+1) := by
      rw [effectiveMass,neg_neg,Real.exp_log (div_pos (h.pos _) (h.pos _)),
        mul_div_cancel₀ _ (h.pos _).ne']
    obtain ⟨_,hl,hu⟩ := h.bounds n
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc,← he]
    exact ⟨mul_le_mul ih.1 (Real.exp_le_exp.mpr (neg_le_neg hu)) (Real.exp_pos _).le
      (h.pos _).le,mul_le_mul ih.2 (Real.exp_le_exp.mpr (neg_le_neg hl))
        (Real.exp_pos _).le ((h.pos _).le.trans ih.2)⟩

theorem isGLB : IsGLB (Set.range (effectiveMass u)) (correlationMass u) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (h.bounds n).2.1
  · exact fun _ ha => ge_of_tendsto h.effective_limit
      (Eventually.of_forall fun n => ha (Set.mem_range_self n))

/-- The lower estimate holds for every rate strictly above the mass.
We do not assume there is a spectral atom at the edge. -/
theorem lower_iff (a : ℝ) : correlationMass u ≤ a ↔
    ∀ b > a, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * Real.exp (-b) ^ n ≤ u n := by
  constructor
  · intro ha b hb
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.effective_limit.eventually
      (gt_mem_nhds (ha.trans_lt hb)))
    let z (n : ℕ) := u n / Real.exp (-b)^n
    obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image (Finset.range (N+1)) z
      ⟨0,Finset.mem_range.mpr (by omega)⟩
    refine ⟨z m,div_pos (h.pos m) (pow_pos (Real.exp_pos _) m),fun n => ?_⟩
    rw [← le_div_iff₀ (pow_pos (Real.exp_pos _) n)]
    change z m ≤ z n
    induction n with
    | zero => exact hmin _ (Finset.mem_range.mpr (by omega))
    | succ n ih =>
      by_cases hn : n < N
      · exact hmin _ (Finset.mem_range.mpr (by omega))
      refine ih.trans ?_
      have he := Real.exp_le_exp.mpr (neg_le_neg (hN n (le_of_not_gt hn)).le)
      rw [effectiveMass,neg_neg,Real.exp_log (div_pos (h.pos _) (h.pos _)),
        le_div_iff₀ (h.pos n)] at he
      unfold z
      rw [pow_succ',← div_div,div_le_div_iff_of_pos_right (pow_pos (Real.exp_pos _) _)]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])
  · intro H
    by_contra! hlt
    obtain ⟨b,hb,hb'⟩ := exists_between hlt
    obtain ⟨c,hc,hl⟩ := H b hb
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_pos (Real.exp_pos (-correlationMass u)) (Real.exp_pos (-b))).le
      ((div_lt_one (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (neg_lt_neg hb')))).const_mul (u 0)
    have hbad : c ≤ u 0 * 0 := by
      apply ge_of_tendsto ht
      refine Eventually.of_forall fun n => ?_
      rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos (Real.exp_pos _) n)]
      exact (hl n).trans (h.envelope n).2
    exact hc.not_ge (by simpa using hbad)

end ReflectedDecay
end YangMills.OS
