import YangMills.OS.WilsonSiteAction

/-! # Exchanging an arbitrary finite region in two Wilson laws

The two laws may differ. Remove interactions at all centers in A.
Haar averaging then permits the exchange of any set of sites whose
incident interactions were all removed.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

abbrev Pair (k : ℕ) := Config k × Config k

variable {k : ℕ} {β : ℝ} {μ ν : ProbabilityMeasure (Config k)}

def mix (R : Finset Point) (p : Pair k) : Config k :=
  assemble fun z => if z ∈ R then read p.2 z else read p.1 z

def trade (R : Finset Point) (p : Pair k) : Pair k := (mix R p,mix R p.swap)

theorem read_mix (R : Finset Point) (p : Pair k) (z : Point) :
    read (mix R p) z = if z ∈ R then read p.2 z else read p.1 z := rfl

@[fun_prop] theorem continuous_mix (R : Finset Point) : Continuous (mix (k := k) R) := by
  apply continuous_assemble.comp
  apply continuous_pi
  intro z
  by_cases h : z ∈ R <;> simp only [h,↓reduceIte] <;> fun_prop

@[fun_prop] theorem continuous_trade (R : Finset Point) : Continuous (trade (k := k) R) := by
  unfold trade
  exact (continuous_mix R).prodMk ((continuous_mix R).comp continuous_swap)

theorem trade_insert (R : Finset Point) (z : Point) (hz : z ∉ R) (p : Pair k) :
    trade (Insert.insert z R) p = trade R (trade {z} p) := by
  apply Prod.ext <;> apply read_ext <;> intro x <;>
    by_cases h : x = z <;> simp [trade,read_mix,h,hz]

theorem trade_empty (p : Pair k) : trade ∅ p = p := by
  apply Prod.ext <;> apply read_ext <;> intro x <;> simp [trade,read_mix]

def turn (z : Point) (c : Block k × Block k) (p : Pair k) : Pair k :=
  (pin z c.1 * p.1,pin z c.2 * p.2)

theorem trade_turn (z : Point) (p : Pair k) (c : Block k × Block k) :
    let a := (read p.1 z,read p.2 z)
    trade {z} (turn z c p) = turn z (c.swap * (a.swap * a⁻¹)) p := by
  dsimp only
  apply Prod.ext <;> apply read_ext <;> intro x <;> by_cases h : x = z <;>
    simp [trade,read_mix,turn,read_mul,read_pin,h,mul_assoc]

variable [NeZero k]

def bare (β : ℝ) (A : Finset Point) (w : Config k) := Real.exp (-(β * energy A w))

@[fun_prop] theorem continuous_bare (β : ℝ) (A : Finset Point) :
    Continuous (bare (k := k) β A) := by unfold bare; fun_prop

theorem LawAt.remove {A : Finset Point} {z : Point} (h : LawAt β μ z) (hz : roots z ⊆ A)
    (b : Block k) (F : Config k → ℝ) (hf : Continuous F) :
    expect μ (fun w => bare β A w * F (pin z b * w)) =
    expect μ (fun w => bare β A w * F w) := by
  let B := A \ roots z
  have he (w : Config k) : energy B (pin z b * w) = energy B w := by
    refine sum_congr rfl fun a ha => action_local a fun x hx => ?_
    have hn : x ≠ z := by
      rintro rfl
      exact (mem_sdiff.mp ha).2 (mem_roots.mpr hx)
    simp [read_mul,read_pin,hn]
  have hw (w : Config k) : bare β (roots z) w * bare β B w = bare β A w := by
    have e : energy (roots z) w + energy B w = energy A w := by rw [add_comm]; exact sum_sdiff hz
    unfold bare
    rw [← Real.exp_add,← e,mul_add,neg_add]
  have hb (w : Config k) : bare β B (pin z b * w) = bare β B w := by rw [bare,he]; rfl
  have H := h b (fun w => bare β B w * F w) (by fun_prop)
  change expect μ (fun w => bare β (roots z) w * (bare β B (pin z b * w) * F (pin z b * w))) =
    expect μ (fun w => bare β (roots z) w * (bare β B w * F w)) at H
  simp only [hb,← mul_assoc,hw] at H
  exact H

abbrev replicas (μ ν : ProbabilityMeasure (Config k)) :=
  (μ : Measure (Config k)).prod (ν : Measure (Config k))

def weight₂ (β : ℝ) (A : Finset Point) (p : Pair k) :=
  bare β A p.1 * bare β A p.2

@[fun_prop] theorem continuous_weight₂ (β : ℝ) (A : Finset Point) :
    Continuous (weight₂ (k := k) β A) := by unfold weight₂; fun_prop

variable {A R : Finset Point} {z : Point}

theorem LawAt.turn_integral (h : LawAt β μ z) (g : LawAt β ν z) (hz : roots z ⊆ A)
    (c : Block k × Block k) (F : Pair k → ℝ) (hf : Continuous F) :
    (∫ p, weight₂ β A p * F (turn z c p) ∂replicas μ ν) =
    ∫ p, weight₂ β A p * F p ∂replicas μ ν := by
  let H (x : Config k) := ∫ y, bare β A y * F (x,y) ∂(ν : Measure _)
  have hc : Continuous H :=
    continuous_average _ (f := fun x y => bare β A y * F (x,y)) (by fun_prop)
  have he (x : Config k) :
      (∫ y, bare β A y * F (x, pin z c.2 * y) ∂(ν : Measure _)) = H x :=
    g.remove hz c.2 (fun y => F (x,y)) (by fun_prop)
  unfold weight₂ turn
  rw [integral_prod _ (test_integrable (by fun_prop)),integral_prod _ (test_integrable (by fun_prop))]
  simp only [mul_assoc,integral_const_mul,he]
  exact h.remove hz c.1 H hc

abbrev blockHaar (k : ℕ) [NeZero k] : Measure (Block k) :=
  (WilsonSlab.vertexHaar (Fin 3) k).prod (sunHaarProb k)

theorem LawAt.trade_one (h : LawAt β μ z) (g : LawAt β ν z) (hz : roots z ⊆ A)
    (F : Pair k → ℝ) (hf : Continuous F) :
    (∫ p, weight₂ β A p * F (trade {z} p) ∂replicas μ ν) =
    ∫ p, weight₂ β A p * F p ∂replicas μ ν := by
  let ρ := (blockHaar k).prod (blockHaar k)
  have hav (H : Pair k → ℝ) (hc : Continuous H) :
      (∫ p, weight₂ β A p * H p ∂replicas μ ν) =
      ∫ p, weight₂ β A p * (∫ c, H (turn z c p) ∂ρ) ∂replicas μ ν := by
    have e := swap_average ρ (replicas μ ν) (fun c p => weight₂ β A p * H (turn z c p))
      (by unfold turn; fun_prop)
    simp only [h.turn_integral g hz _ H hc,integral_const_mul,integral_const,probReal_univ,one_smul] at e
    exact e
  rw [hav (fun p => F (trade {z} p)) (by fun_prop),hav F hf]
  apply integral_congr_ae
  filter_upwards [] with p
  congr 1
  let a := (read p.1 z,read p.2 z)
  have he (c : Block k × Block k) :
      F (trade {z} (turn z c p)) = F (turn z (c.swap * (a.swap * a⁻¹)) p) :=
    congrArg F (trade_turn z p c)
  simp_rw [he]
  rw [integral_prod_swap (fun c => F (turn z (c * (a.swap * a⁻¹)) p)),
    integral_mul_right_eq_self (fun c => F (turn z c p))]

theorem trade_integral (h : ∀ z ∈ R, LawAt β μ z) (g : ∀ z ∈ R, LawAt β ν z)
    (hr : ∀ z ∈ R, roots z ⊆ A) (F : Pair k → ℝ) (hf : Continuous F) :
    (∫ p, weight₂ β A p * F (trade R p) ∂replicas μ ν) =
    ∫ p, weight₂ β A p * F p ∂replicas μ ν := by
  induction R using Finset.induction_on with
  | empty => simp only [trade_empty]
  | @insert z R hz ih =>
    simp_rw [trade_insert R z hz]
    have hm := mem_insert_self z R
    rw [(h z hm).trade_one (g z hm) (hr z hm) (fun p => F (trade R p)) (by fun_prop)]
    exact ih (fun x hx => h x (mem_insert_of_mem hx)) (fun x hx => g x (mem_insert_of_mem hx))
      (fun x hx => hr x (mem_insert_of_mem hx))

end YangMills.OS.SpatialGraph.Thermo
