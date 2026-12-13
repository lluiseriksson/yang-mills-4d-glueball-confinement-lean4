import YangMills.OS.WilsonReplica
import YangMills.OS.WilsonTaxicab

/-! # Cancellation of terms disconnected from the exterior -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Finset TemporalClusters
open scoped WilsonCylinder Classical
set_option synthInstance.maxSize 4096

variable {k r : ℕ} {β : ℝ} {μ ν : ProbabilityMeasure (Config k)}

/-- Both kinds of outgoing links at sites in S are allowed, with no
gauge-invariance or reflection requirement on the continuous function. -/
def OnSites (S : Finset Point) (F : Config k → ℝ) : Prop :=
  ∀ w v, (∀ x ∈ S, read w x = read v x) → F w = F v

def Local (F : Config k → ℝ) : Prop := ∃ S, OnSites S F

def contrast (F G : Config k → ℝ) (p : Pair k) := (F p.1 - F p.2) * G p.1

def interior (r : ℕ) (B : Finset (patch r)) : Finset Point :=
  (box r).filter fun x => ¬ Reach (sites (patch r)) (depth r) B x

theorem mem_interior {B : Finset (patch r)} {x : Point} :
    x ∈ interior r B ↔ ¬ Reach (sites (patch r)) (depth r) B x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_box ?_,h⟩⟩
  have hn : depth r x ≠ 0 := fun he => h (.start he)
  unfold depth at hn
  omega

theorem interior_roots (B : Finset (patch r)) (x) (hx : x ∈ interior r B) :
    roots x ⊆ patch r :=
  fun _ ha => mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,ha⟩

theorem contrast_trade {S T : Finset Point} {F G : Config k → ℝ}
    (hs : OnSites S F) (ht : OnSites T G) (hout : ∀ x ∈ T, depth r x = 0)
    (B : Finset (patch r)) (hd : ∀ x : S, ¬ Reach (sites (patch r)) (depth r) B x)
    (p : Pair k) : contrast F G (trade (interior r B) p) = -contrast F G p := by
  let R := interior r B
  have he (x) (hx : x ∈ S) : x ∈ R := mem_interior.mpr (hd ⟨x,hx⟩)
  have ho (x) (hx : x ∈ T) : x ∉ R := fun h => mem_interior.mp h (.start (hout x hx))
  have h₁ : F (mix R p) = F p.2 := hs _ _ fun x hx => by simp [read_mix,he x hx]
  have h₂ : F (mix R p.swap) = F p.1 := hs _ _ fun x hx => by simp [read_mix,he x hx]
  have h₃ : G (mix R p) = G p.1 := ht _ _ fun x hx => by simp [read_mix,ho x hx]
  change (F (mix R p) - F (mix R p.swap)) * G (mix R p) = _
  rw [h₁,h₂,h₃,contrast]
  ring

variable [NeZero k]

def active (β : ℝ) (A : Finset Point) (a : A) (p : Pair k) :=
  Real.exp (12*β + β * action a.val p.1 + β * action a.val p.2) - 1

@[fun_prop] theorem continuous_active (β : ℝ) (A : Finset Point) (a : A) :
    Continuous (active (k := k) β A a) := by unfold active; fun_prop

theorem active_bound (hb : 0 ≤ β) (hw : β ≤ Real.log (393/392) / 4)
    (A : Finset Point) (a : A) (p : Pair k) :
    0 ≤ active β A a p ∧ active β A a p ≤ 1/50 := by
  have upper : Real.exp (24*β) ≤ 1 + 1/50 := by
    have le : Real.exp (4*β) ≤ 393/392 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      linarith
    rw [show 24*β = (6 : ℕ) * (4*β) by norm_num; ring,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le le 6).trans (by norm_num)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (action_bound a.val p.1)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (action_bound a.val p.2)
  rw [active,sub_nonneg,Real.one_le_exp_iff,sub_le_iff_le_add,add_comm (1/50 : ℝ)]
  exact ⟨by nlinarith,le_trans (Real.exp_le_exp.mpr (by nlinarith)) upper⟩

theorem restore (β : ℝ) (A : Finset Point) (p : Pair k) :
    weight₂ β A p * ∏ a : A, (1 + active β A a p) =
      Real.exp ((A.card : ℝ) * (12*β)) := by
  simp only [active,add_sub_cancel,weight₂,bare,← Real.exp_sum,← Real.exp_add]
  congr 1
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
    ← mul_sum,← mul_sum,sum_coe_sort A (fun x => action x p.1),sum_coe_sort A (fun x => action x p.2)]
  unfold energy
  ring

theorem active_trade (B : Finset (patch r)) (a : patch r) (ha : a ∈ B) (p : Pair k) :
    active β (patch r) a (trade (interior r B) p) = active β (patch r) a p := by
  let R := interior r B
  have e (x) (hx : x ∈ stencil a.val) (y) (hy : y ∈ stencil a.val) (h : x ∈ R) : y ∈ R :=
    mem_interior.mpr fun ht => mem_interior.mp h (.step ha hx hy ht)
  by_cases h : ∃ x ∈ stencil a.val, x ∈ R
  · obtain ⟨x,hx,hr⟩ := h
    have he (q : Pair k) : action a.val (mix R q) = action a.val q.2 :=
      action_local _ fun y hy => by simp [read_mix,e x hx y hy hr]
    unfold active trade
    rw [he p,he p.swap,add_right_comm]
    rfl
  · have hn (y) (hy : y ∈ stencil a.val) : y ∉ R := fun hr => h ⟨y,hy,hr⟩
    have he (q : Pair k) : action a.val (mix R q) = action a.val q.1 :=
      action_local _ fun y hy => by simp [read_mix,hn y hy]
    unfold active trade
    rw [he p,he p.swap]
    rfl

/-- The two replicas need only satisfy the local identity inside this ball. -/
def BallLaw (β : ℝ) (μ : ProbabilityMeasure (Config k)) (r : ℕ) : Prop :=
  ∀ z, length₁ z ≤ r → LawAt β μ z

theorem LocalLaw.ball (h : LocalLaw β μ) (r : ℕ) : BallLaw β μ r := fun z _ => h z

theorem BallLaw.cancel (h : BallLaw β μ r) (g : BallLaw β ν r)
    {S T : Finset Point} {F G : C(Config k,ℝ)} (hs : OnSites S F) (ht : OnSites T G)
    (hout : ∀ x ∈ T, depth r x = 0) (B : Finset (patch r))
    (hd : ∀ x : S, ¬ Reach (sites (patch r)) (depth r) B x) :
    (∫ p, weight₂ β (patch r) p * (∏ a ∈ B, active β (patch r) a p) *
      contrast F G p ∂replicas μ ν) = 0 := by
  let H (p : Pair k) := (∏ a ∈ B, active β (patch r) a p) * contrast F G p
  have hc : Continuous H := by unfold H contrast; fun_prop
  have he (p : Pair k) : H (trade (interior r B) p) = -H p := by
    have hp : (∏ a ∈ B, active β (patch r) a (trade (interior r B) p)) =
        ∏ a ∈ B, active β (patch r) a p := prod_congr rfl fun a ha => active_trade B a ha p
    simp only [H,hp,contrast_trade hs ht hout B hd,mul_neg]
  have hl (z) (hz : z ∈ interior r B) : length₁ z ≤ r := by
    have hn : depth r z ≠ 0 := fun he => mem_interior.mp hz (.start he)
    unfold depth at hn
    omega
  have hi := trade_integral (fun z hz => h z (hl z hz)) (fun z hz => g z (hl z hz))
    (interior_roots B) H hc
  simp only [he,mul_neg,integral_neg] at hi
  simp_rw [mul_assoc]
  change (∫ p, weight₂ β (patch r) p * H p ∂replicas μ ν) = 0
  linarith

end YangMills.OS.SpatialGraph.Thermo
