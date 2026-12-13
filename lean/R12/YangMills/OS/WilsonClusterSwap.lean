import YangMills.OS.WilsonInteractions
import YangMills.OS.VacuumChain

/-!
# Cancellation in the doubled Wilson path integral

Shift the two-copy log weight of each interaction by 2β so that the
active term is nonnegative. Swap all sites reachable from time zero.
Every active interaction is exchanged in full or left unchanged. If
time n is untouched, the observable changes sign and its integral vanishes.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice Slice.Ground TemporalClusters
open scoped WilsonCylinder Classical

theorem parallel_preserving {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : I → X × X → X × X)
    (h : ∀ i, MeasurePreserving (f i) (μ.prod μ) (μ.prod μ)) :
    let ν := Measure.pi fun _ : I => μ
    MeasurePreserving (fun p : (I → X) × (I → X) =>
      (fun i => (f i (p.1 i,p.2 i)).1,fun i => (f i (p.1 i,p.2 i)).2))
      (ν.prod ν) (ν.prod ν) := by
  have he := measurePreserving_arrowProdEquivProdArrow X X I (fun _ => μ) (fun _ => μ)
  exact he.comp ((measurePreserving_pi _ _ h).comp he.symm)

variable (G : SpatialGraph) {n k : ℕ}

abbrev Double (k n : ℕ) := G.Chain k n × G.Chain k n

def exchange (r : G.Site n → Prop) (p : G.Double k n) : G.Double k n :=
  (fun i e => if r (i,e) then p.2 i e else p.1 i e,
   fun i e => if r (i,e) then p.1 i e else p.2 i e)

variable [NeZero k]

abbrev doubleHaar (k n : ℕ) [NeZero k] :=
  (chainHaar (G.μ k) n).prod (chainHaar (G.μ k) n)

theorem exchange_integral (r : G.Site n → Prop) (F : G.Double k n → ℝ) :
    (∫ p, F (G.exchange r p) ∂G.doubleHaar k n) = ∫ p, F p ∂G.doubleHaar k n := by
  let f (i : Fin (n+1)) (e : G.E) : Color k × Color k → Color k × Color k :=
    if r (i,e) then Prod.swap else id
  have hf (i e) : MeasurePreserving (f i e) ((sunHaarProb k).prod (sunHaarProb k))
      ((sunHaarProb k).prod (sunHaarProb k)) := by
    unfold f
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have h := parallel_preserving (G.μ k) _ (fun i =>
    parallel_preserving (sunHaarProb k) (f i) (hf i))
  have hp : MeasurePreserving (G.exchange r) (G.doubleHaar k n) (G.doubleHaar k n) := by
    convert h using 1
    ext p i e <;> simp only [exchange,f] <;> split <;> rfl
  have hi : Function.Involutive (G.exchange (k := k) r) := by
    intro p
    ext i e <;> simp only [exchange] <;> split <;> rfl
  let E : G.Double k n ≃ᵐ G.Double k n :=
    ⟨⟨G.exchange r,G.exchange r,hi,hi⟩,hp.measurable,hp.measurable⟩
  exact hp.integral_comp E.measurableEmbedding F

def value (a : G.Bond n) (p : G.Chain k n) :=
  G.score (p a.1.castSucc) (p a.1.succ) a.2

def activity (β : ℝ) (a : G.Bond n) (p : G.Double k n) :=
  Real.exp (2*β + β * G.value a p.1 + β * G.value a p.2) - 1

theorem activity_continuous (β : ℝ) (a : G.Bond n) :
    Continuous (G.activity (k := k) β a) := by
  have hp : Continuous (fun p : G.Chain k n => (p a.1.castSucc,p a.1.succ)) := by fun_prop
  have hc := (G.score_continuous (k := k) a.2).comp hp
  change Continuous (G.value (k := k) a) at hc
  unfold activity
  fun_prop

theorem activity_range {β : ℝ} (hb : 0 ≤ β) (a : G.Bond n) (p : G.Double k n) :
    0 ≤ G.activity β a p ∧ G.activity β a p ≤ Real.exp (4*β) - 1 := by
  have hv (x : G.Chain k n) : |G.value a x| ≤ 1 := G.score_bound _ _ _
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hv p.1)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hv p.2)
  rw [activity,sub_nonneg,Real.one_le_exp_iff,sub_le_sub_iff_right,Real.exp_le_exp]
  constructor <;> nlinarith

def boundary {β : ℝ} (hb : 0 ≤ β) (p : G.Double k n) :=
  let R := G.ground k hb
  (∏ _i : Fin n, (R.eigenvalue⁻¹ * R.eigenvalue⁻¹ *
    ∏ _a : G.E ⊕ G.F, Real.exp (-2*β))) *
    ((R.ψ.val (p.1 0) * R.ψ.val (p.1 (Fin.last n))) *
      (R.ψ.val (p.2 0) * R.ψ.val (p.2 (Fin.last n))))

variable {β : ℝ}

theorem boundary_continuous (hb : 0 ≤ β) :
    Continuous (G.boundary (k := k) (n := n) hb) := by
  unfold boundary
  fun_prop

theorem boundary_nonneg (hb : 0 ≤ β) (p : G.Double k n) : 0 ≤ G.boundary hb p := by
  have hp := (G.ground k hb).pos
  have hr := (G.ground k hb).scale_pos
  unfold boundary
  dsimp only
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (mul_nonneg (mul_nonneg (hp _).le (hp _).le) (mul_nonneg (hp _).le (hp _).le))

theorem double_weight (hb : 0 ≤ β) (p : G.Double k n) :
    G.boundary hb p * (∏ a, (1 + G.activity β a p)) =
      (G.ground k hb).density p.1 * (G.ground k hb).density p.2 := by
  let R := G.ground k hb
  have h (i : Fin n) (a : G.E ⊕ G.F) :
      Real.exp (-2*β) * (1 + G.activity β (i,a) p) =
      Real.exp (β * G.value (i,a) p.1) * Real.exp (β * G.value (i,a) p.2) := by
    rw [activity, add_sub_cancel, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hs (i : Fin n) : (R.eigenvalue⁻¹ * R.eigenvalue⁻¹ *
      ∏ _a : G.E ⊕ G.F, Real.exp (-2*β)) * (∏ a, (1 + G.activity β (i,a) p)) =
      R.normalized (p.1 i.castSucc,p.1 i.succ) * R.normalized (p.2 i.castSucc,p.2 i.succ) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [h]
    simp only [normalized,ContinuousMap.smul_apply,smul_eq_mul,G.wilson_product,
      Finset.prod_mul_distrib,value]
    ring
  rw [Fintype.prod_prod_type]
  unfold boundary density chain
  dsimp only
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  dsimp only [R] at hs
  simp_rw [hs]
  rw [Finset.prod_mul_distrib]
  ring

variable [DecidableEq G.E]

theorem active_exchange (B : Finset (G.Bond n)) (a : G.Bond n) (ha : a ∈ B)
    (p : G.Double k n) : G.activity β a (G.exchange (Reach G.support G.time B) p) =
      G.activity β a p := by
  let r := Reach G.support G.time B
  by_cases h : ∃ y ∈ G.support a, r y
  · obtain ⟨y,hy,hr⟩ := h
    have hall (x) (hx : x ∈ G.support a) : r x := .step ha hx hy hr
    have h₁ : G.value a (G.exchange r p).1 = G.value a p.2 :=
      G.score_local a fun x hx => if_pos (hall x hx)
    have h₂ : G.value a (G.exchange r p).2 = G.value a p.1 :=
      G.score_local a fun x hx => if_pos (hall x hx)
    rw [activity,activity,h₁,h₂,add_right_comm]
  · have hn (x) (hx : x ∈ G.support a) : ¬ r x := fun hr => h ⟨x,hx,hr⟩
    have h₁ : G.value a (G.exchange r p).1 = G.value a p.1 :=
      G.score_local a fun x hx => if_neg (hn x hx)
    have h₂ : G.value a (G.exchange r p).2 = G.value a p.2 :=
      G.score_local a fun x hx => if_neg (hn x hx)
    rw [activity,activity,h₁,h₂]

theorem disconnected_cancel (hb : 0 ≤ β) (f : G.invariant k) (B : Finset (G.Bond n))
    (h : ∀ e, ¬ Reach G.support G.time B (Fin.last n,e)) :
    (∫ p, G.boundary hb p * (∏ a ∈ B, G.activity β a p) * difference f.val p
      ∂G.doubleHaar k n) = 0 := by
  let r := Reach G.support G.time B
  let H (p : G.Double k n) :=
    G.boundary hb p * (∏ a ∈ B, G.activity β a p) * difference f.val p
  have neg (p : G.Double k n) : H (G.exchange r p) = -H p := by
    have h0 (e : G.E) : r (0,e) := .start rfl
    have lo : (G.exchange r p).1 0 = p.2 0 := funext fun e => if_pos (h0 e)
    have lo' : (G.exchange r p).2 0 = p.1 0 := funext fun e => if_pos (h0 e)
    have hi : (G.exchange r p).1 (Fin.last n) = p.1 (Fin.last n) := funext fun e => if_neg (h e)
    have hi' : (G.exchange r p).2 (Fin.last n) = p.2 (Fin.last n) := funext fun e => if_neg (h e)
    have eq : (∏ a ∈ B, G.activity β a (G.exchange r p)) = ∏ a ∈ B, G.activity β a p :=
      Finset.prod_congr rfl fun a ha => G.active_exchange B a ha p
    simp only [H,eq,boundary,difference,lo,lo',hi,hi']
    ring
  have he := G.exchange_integral r H
  simp_rw [neg] at he
  rw [integral_neg] at he
  change (∫ p, H p ∂G.doubleHaar k n) = 0
  linarith

end YangMills.OS.SpatialGraph
