import YangMills.OS.TemporalClusters
import YangMills.OS.WilsonGraphTransfer

/-!
# Local interactions of the Wilson chain

One time step has a term per edge and a term per face. The latter is
the average of its two boundary traces. The load of an edge counts
incident interactions weighted by the number of spatial links they use.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open TemporalClusters Finset
open scoped WilsonCylinder

variable (G : SpatialGraph) {n k : ℕ}

abbrev Site (n : ℕ) := Fin (n+1) × G.E
abbrev Bond (n : ℕ) := Fin n × (G.E ⊕ G.F)
abbrev Chain (k n : ℕ) := Fin (n+1) → G.Links k

def time (x : G.Site n) := x.1.val

theorem hol_congr {x y : G.Links k} (w : List (G.E × Bool))
    (h : ∀ i ∈ w.map Prod.fst, x i = y i) : G.hol x w = G.hol y w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases i with ⟨e,_|_⟩ <;> simp only [List.map_cons,List.forall_mem_cons] at h <;>
      rw [hol,hol,h.1,ih h.2]

variable [DecidableEq G.E]

def scope : G.E ⊕ G.F → Finset G.E
  | .inl e => {e}
  | .inr p => ((G.word p).map Prod.fst).toFinset

def load (e : G.E) : ℕ :=
  ∑ a : G.E ⊕ G.F, if e ∈ G.scope a then (G.scope a).card else 0

def support (a : G.Bond n) : Finset (G.Site n) :=
  ({a.1.castSucc,a.1.succ} : Finset _) ×ˢ G.scope a.2

theorem time_step (a : G.Bond n) (x : G.Site n) (hx : x ∈ G.support a)
    (y : G.Site n) (hy : y ∈ G.support a) : G.time x ≤ G.time y + 1 := by
  simp only [support,mem_product,mem_insert,mem_singleton] at hx hy
  unfold time
  rcases hx.1 with h|h <;> rcases hy.1 with g|g <;> rw [h,g] <;> simp
  omega

theorem degree_bound {L : ℕ} (h : ∀ e, G.load e ≤ L) (x : G.Site n) :
    (∑ a ∈ incident G.support x, ((G.support a).card : ℝ)) ≤ 4 * (L : ℝ) := by
  let J := univ.filter fun i : Fin n => x.1 ∈ ({i.castSucc,i.succ} : Finset _)
  have hj : J.card ≤ 2 := by
    let l := univ.filter fun i : Fin n => x.1 = i.castSucc
    let r := univ.filter fun i : Fin n => x.1 = i.succ
    have hl : l.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      Fin.castSucc_injective _ ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have hr : r.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      Fin.succ_injective _ ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have he : J = l ∪ r := by ext; simp [J,l,r]
    rw [he]
    exact (card_union_le _ _).trans (add_le_add hl hr)
  let A := univ.filter fun a => x.2 ∈ G.scope a
  have ha : (∑ a ∈ A, (G.scope a).card) ≤ L := by
    unfold A
    rw [sum_filter]
    exact h _
  have he : incident G.support x = J ×ˢ A := by
    ext a
    simp [incident,support,J,A]
  have hb (a : G.Bond n) : (G.support a).card ≤ 2 * (G.scope a.2).card := by
    rw [support,card_product]
    exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (by simp))
  have hs : (∑ a ∈ incident G.support x, (G.support a).card) ≤ 4 * L := by
    refine (sum_le_sum (fun a _ => hb a)).trans ?_
    rw [he,sum_product]
    simp only [← mul_sum,sum_const,smul_eq_mul]
    rw [show 4 * L = 2 * (2 * L) by ring]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hj ha)
  exact_mod_cast hs

variable [NeZero k]

def score (x y : G.Links k) : G.E ⊕ G.F → ℝ
  | .inl e => traceProbe k (x e * (y e)⁻¹)
  | .inr p => (G.loopTrace k (G.word p) x + G.loopTrace k (G.word p) y) / 2

omit [DecidableEq G.E] in
theorem score_bound (x y : G.Links k) (a : G.E ⊕ G.F) : |G.score x y a| ≤ 1 := by
  cases a with
  | inl e => exact traceProbe_bound _
  | inr p =>
    have h (z : G.Links k) : |G.loopTrace k (G.word p) z| ≤ 1 := traceProbe_bound _
    rw [score,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((abs_add_le _ _).trans ((add_le_add (h x) (h y)).trans (by norm_num)))

omit [DecidableEq G.E] in
theorem score_continuous (a : G.E ⊕ G.F) :
    Continuous (fun p : G.Links k × G.Links k => G.score p.1 p.2 a) := by
  cases a with
  | inl e => exact (traceProbe_continuous k).comp (by fun_prop)
  | inr p => simp only [score]; fun_prop

theorem score_local (a : G.Bond n) {p q : G.Chain k n}
    (h : ∀ x ∈ G.support a, p x.1 x.2 = q x.1 x.2) :
    G.score (p a.1.castSucc) (p a.1.succ) a.2 =
      G.score (q a.1.castSucc) (q a.1.succ) a.2 := by
  rcases a with ⟨i,e|b⟩
  · have l := h (i.castSucc,e) (by simp [support,scope])
    have r := h (i.succ,e) (by simp [support,scope])
    simp only [score,l,r]
  · have l := G.hol_congr (x := p i.castSucc) (y := q i.castSucc) (G.word b)
      fun e he => h (i.castSucc,e) (by simp [support,scope,he])
    have r := G.hol_congr (x := p i.succ) (y := q i.succ) (G.word b)
      fun e he => h (i.succ,e) (by simp [support,scope,he])
    simp only [score,loopTrace,ContinuousMap.coe_mk,l,r]

omit [DecidableEq G.E] in
theorem wilson_product (β : ℝ) (x y : G.Links k) :
    G.wilson k β (x,y) = ∏ a, Real.exp (β * G.score x y a) := by
  rw [← Real.exp_sum,G.wilson_eq,Fintype.sum_sum_type]
  simp only [score,potential,ContinuousMap.sum_apply,mul_div_assoc',← sum_div,
    ← mul_sum,sum_add_distrib]
  congr 1
  ring

end YangMills.OS.SpatialGraph
