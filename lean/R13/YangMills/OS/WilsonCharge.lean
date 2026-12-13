import YangMills.OS.WilsonCenterCuts

/-!
# Detecting and retaining center charge

Finite support lets us detect a nontrivial sheet character at a single
link. Multiplication by a plaquette or its conjugate retains all sheet
characters except possibly the one over its base.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo.Center

open TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {i j : Axis} {S : Finset Cell} {F G : Config k → ℂ}

structure EigenTest (i : Axis) (F : Config k → ℂ) : Prop where
  cont : Continuous F
  bound : ∀ w, ‖F w‖ ≤ 1
  finite : ∃ t : Finset Point, ∀ w v, (∀ x ∈ t, read w x = read v x) → F w = F v
  eigen : ∀ x : Point, ∃ c : ℂ, ∀ w, F (twist i {x} * w) = c * F w

theorem word_eigen (i : Axis) (ls : List Letter) : EigenTest i (wilsonWord k ls) :=
  ⟨(wilsonWord k ls).continuous,norm_wilsonWord_le ls,⟨_,word_local k ls⟩,
    fun x => ⟨_,fun w => word_twist i {x} w ls⟩⟩

theorem EigenTest.mul (hf : EigenTest i F) (hg : EigenTest i G) :
    EigenTest i (fun w => F w * G w) := by
  refine ⟨hf.cont.mul hg.cont,fun w => ?_,?_,?_⟩
  · rw [norm_mul]
    exact mul_le_one₀ (hf.bound w) (norm_nonneg _) (hg.bound w)
  · obtain ⟨t,ht⟩ := hf.finite
    obtain ⟨u,hu⟩ := hg.finite
    exact ⟨t ∪ u,fun w v he => congrArg₂ (· * ·)
      (ht w v fun x hx => he x (mem_union_left _ hx))
      (hu w v fun x hx => he x (mem_union_right _ hx))⟩
  · intro x
    obtain ⟨a,ha⟩ := hf.eigen x
    obtain ⟨b,hb⟩ := hg.eigen x
    exact ⟨a*b,fun w => by rw [ha,hb,mul_mul_mul_comm]⟩

theorem EigenTest.conj (hf : EigenTest i F) : EigenTest i (fun w => starRingEnd ℂ (F w)) := by
  refine ⟨hf.cont.star,fun w => by simpa using hf.bound w,?_,?_⟩
  · obtain ⟨t,ht⟩ := hf.finite
    exact ⟨t,fun w v he => congrArg _ (ht w v he)⟩
  · intro x
    obtain ⟨c,hc⟩ := hf.eigen x
    exact ⟨starRingEnd ℂ c,fun w => by rw [hc,map_mul]⟩

structure Charged (i j : Axis) (S : Finset Cell) (F : Config k → ℂ) : Prop
    extends EigenTest i F where
  phase : ∀ p ∈ S, ∀ w, F (twist i (sheet i j p) * w) = rootOfUnity k * F w

private theorem finite_twist (h : ∀ x w, F (twist i {x} * w) = F w)
    (t : Finset Point) (w : Config k) : F (twist i t * w) = F w := by
  induction t using Finset.induction_on with
  | empty =>
    have e : twist i (↑(∅ : Finset Point)) = (1 : Config k) := by
      apply read_ext
      intro x
      simp only [twist,read_assemble,coe_empty,Set.notMem_empty,↓reduceIte]
      rfl
    rw [e,one_mul]
  | @insert a t ha ih =>
    have e : twist i (↑(Insert.insert a t)) = twist i {a} * twist i (↑t : Set Point)
        (k := k) := by
      apply read_ext
      intro x
      by_cases hx : x = a
      · subst x
        simp [read_mul,twist,ha]
      · simp [read_mul,twist,hx]
    rw [e,mul_assoc,h,ih]

theorem Charged.detect (hf : Charged i j S F) (hk : 2 ≤ k) (hs : S.Nonempty)
    {w : Config k} (hw : F w ≠ 0) :
    ∃ (z : Point) (c : ℂ), c ≠ 1 ∧ ∀ v, F (twist i {z} * v) = c * F v := by
  classical
  by_contra hn
  have inv (x : Point) (v : Config k) : F (twist i {x} * v) = F v := by
    obtain ⟨c,hc⟩ := hf.eigen x
    have e : c = 1 := by_contra fun h => hn ⟨x,c,h,hc⟩
    rw [hc,e,one_mul]
  obtain ⟨p,hp⟩ := hs
  obtain ⟨t,ht⟩ := hf.finite
  let s := sheet i j p
  have e : F (twist i s * w) = F (twist i (↑(t.filter (· ∈ s))) * w) := by
    refine ht _ _ fun x hx => ?_
    simp [read_mul,twist,hx]
  rw [finite_twist inv] at e
  exact rootOfUnity_ne_one k hk (mul_right_cancel₀ hw
    ((hf.phase p hp w).symm.trans (e.trans (one_mul _).symm)))

theorem Charged.attach (hf : Charged i j S F) (hg : EigenTest i G) (p : Cell)
    (h : ∀ q, q ≠ p → ∀ w, G (twist i (sheet i j q) * w) = G w) :
    Charged i j (S.erase p) (fun w => F w * G w) := by
  refine ⟨hf.toEigenTest.mul hg,fun q hq w => ?_⟩
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  rw [hf.phase q hm,h q hne,mul_assoc]

theorem Charged.face (hf : Charged i j S F) (y : Point) {d : Axis} (hd : d ≠ i) :
    let W := wilsonWord k (square y i d)
    Charged i j (S.erase (projection i j y)) (fun w => F w * W w) ∧
    Charged i j (S.erase (projection i j y)) (fun w => F w * starRingEnd ℂ (W w)) := by
  intro W
  have hw : EigenTest i W := word_eigen i _
  have e (q) (hq : q ≠ projection i j y) (w : Config k) :
      W (twist i (sheet i j q) * w) = W w := by
    unfold W
    rw [word_twist,square_misses _ _ _ hd _ _ hq,zpow_zero,one_mul]
  exact ⟨hf.attach hw _ e,hf.attach hw.conj _ fun q hq w => congrArg _ (e q hq w)⟩

end YangMills.OS.SpatialGraph.Thermo.Center
