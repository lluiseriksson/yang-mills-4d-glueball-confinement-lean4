import YangMills.OS.TemporalClusters
import YangMills.OS.WilsonSiteAction

/-! # Four-dimensional distances for the active-interaction expansion -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open Finset TemporalClusters

/-- The ℓ¹ length in the three spatial directions and time. -/
def length₁ (x : Point) : ℕ := (∑ i, (x.1 i).natAbs) + x.2.natAbs

theorem length₁_add (x y : Point) : length₁ (x+y) ≤ length₁ x + length₁ y := by
  simp only [length₁,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  have h := sum_le_sum (s := univ) (fun i _ => Int.natAbs_add_le (x.1 i) (y.1 i))
  rw [sum_add_distrib] at h
  have := Int.natAbs_add_le x.2 y.2
  omega

@[simp] theorem length₁_neg (x : Point) : length₁ (-x) = length₁ x := by simp [length₁]

theorem length₁_step {d : Point} (hd : d ∈ steps) : length₁ d ≤ 1 := by
  rcases mem_insert.mp hd with rfl | h
  · simp [length₁,up]
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  rcases mem_insert.mp hu with rfl | h
  · simp [length₁]
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp [length₁,unitDir,Pi.single_apply,apply_ite Int.natAbs]

theorem length₁_stencil {a x y : Point} (hx : x ∈ stencil a) (hy : y ∈ stencil a) :
    length₁ y ≤ length₁ x + 2 := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  have h := length₁_add (a+d) (-d)
  rw [add_neg_cancel_right,length₁_neg] at h
  have := length₁_add a e
  have := length₁_step hd
  have := length₁_step he
  omega

def box (r : ℕ) : Finset Point :=
  univ.image fun v : (Fin 3 → Fin (2*r+1)) × Fin (2*r+1) =>
    ((fun i => ((v.1 i).val : ℤ) - r), (v.2.val : ℤ) - r)

theorem mem_box {x : Point} {r : ℕ} (h : length₁ x ≤ r) : x ∈ box r := by
  unfold length₁ at h
  have hc (i : Fin 3) : (x.1 i).natAbs ≤ r := by
    have := single_le_sum (f := fun i => (x.1 i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact this.trans ((Nat.le_add_right _ _).trans h)
  let v (t : ℤ) (ht : t.natAbs ≤ r) : Fin (2*r+1) := ⟨(t+r).toNat,by omega⟩
  have hv (t : ℤ) (ht : t.natAbs ≤ r) : ((v t ht).val : ℤ) - r = t := by
    dsimp [v]
    omega
  refine mem_image.mpr ⟨(fun i => v _ (hc i),v x.2 (by omega)),mem_univ _,?_⟩
  exact Prod.ext (funext fun i => hv _ (hc i)) (hv x.2 (by omega))

/-- Sites at depth zero are the entire exterior. -/
def depth (r : ℕ) (x : Point) := (r - length₁ x) / 2

def patch (r : ℕ) : Finset Point := (box r).biUnion roots

def sites (A : Finset Point) (a : A) := stencil a.val

theorem depth_step (r : ℕ) (a : patch r) (x) (hx : x ∈ sites (patch r) a) (y)
    (hy : y ∈ sites (patch r) a) : depth r x ≤ depth r y + 1 := by
  have := length₁_stencil hx hy
  unfold depth
  omega

theorem incident_mem {X B : Type} [Fintype B] {s : B → Finset X} {x : X} {a : B}
    (h : a ∈ incident s x) : x ∈ s a := by
  classical
  exact (mem_filter.mp h).2

theorem sites_degree (A : Finset Point) (x : Point) :
    (∑ a ∈ incident (sites A) x, ((sites A a).card : ℝ)) ≤ 25 := by
  have hc : (incident (sites A) x).card ≤ (roots x).card :=
    card_le_card_of_injOn Subtype.val
      (fun a ha => mem_roots.mpr (incident_mem (s := sites A) (a := a) ha)) Subtype.val_injective.injOn
  have hn : ((incident (sites A) x).card : ℝ) ≤ 5 := by
    exact_mod_cast hc.trans (card_image_le.trans steps_card)
  refine (sum_le_card_nsmul _ _ 5 (fun a _ => ?_)).trans ?_
  · exact_mod_cast (show (sites A a).card ≤ 5 from card_image_le.trans steps_card)
  · rw [nsmul_eq_mul]
    linarith

end YangMills.OS.SpatialGraph.Thermo
