import YangMills.OS.WilsonLocalLaw
import YangMills.OS.WilsonTaxicab

/-! # A torus update on an embedded box

After restriction to a box smaller than the period, a change at all
periodic images of a site is indistinguishable from a single change.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Finset
open scoped WilsonCylinder Fin.CommRing
set_option synthInstance.maxSize 4096

variable {N k m : ℕ} [NeZero N] [NeZero k] {β : ℝ}

theorem box_coord {x : Point} (hx : x ∈ box m) (i : Fin 3) : (x.1 i).natAbs ≤ m := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  have := (v.1 i).isLt
  change (((v.1 i).val : ℤ) - m).natAbs ≤ m
  omega

theorem small_reduce {x : Lattice 3} (h : ∀ i, (x i).natAbs < N)
    (he : reduceSite N x = 0) : x = 0 := by
  funext i
  have hz : (x i : Fin N) = 0 := congrFun he i
  have hd := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff (Fin N) N (x i)).mp hz)
  rw [Int.natAbs_natCast] at hd
  by_contra hn
  exact (not_le_of_gt (h i)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)

theorem centers_small (hN : 2 < N) :
    Set.InjOn (fun d => reduceSite N (-d)) spatialSteps := by
  have hs (d : Lattice 3) (hd : d ∈ spatialSteps) (i : Fin 3) : (d i).natAbs ≤ 1 := by
    rcases mem_insert.mp hd with rfl | h
    · simp
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    simp [unitDir,Pi.single_apply,apply_ite Int.natAbs]
    split <;> decide
  intro d hd e he h
  have hz : reduceSite N (-d - -e) = 0 := by
    funext j
    change ((((-d) j - (-e) j : ℤ) : Fin N)) = 0
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun h j
  apply neg_injective
  apply sub_eq_zero.mp
  apply small_reduce _ hz
  intro i
  have := hs d hd i
  have := hs e he i
  simp only [Pi.sub_apply,Pi.neg_apply]
  omega

theorem near_origin (hN : 2*m < N) {x z : Point} (hx : x ∈ box m) (hz : z ∈ box m) :
    (x-z).2 = 0 ∧ reduceSite N (x-z).1 = 0 ↔ x = z := by
  constructor
  · rintro ⟨ht,he⟩
    have hs : (x-z).1 = 0 := by
      apply small_reduce _ he
      intro i
      have := box_coord hx i
      have := box_coord hz i
      simp only [Prod.fst_sub,Pi.sub_apply]
      omega
    exact sub_eq_zero.mp (Prod.ext hs ht)
  · rintro rfl
    rw [sub_self]
    exact ⟨rfl,by ext; simp [reduceSite]⟩

omit [NeZero k] in
theorem periodic_origin_read (b : Block k) (x : Point) :
    read (periodic (originMove N b)) x =
      if x.2 = 0 ∧ reduceSite N x.1 = 0 then b else 1 := by
  have e := torusRead_move b (1 : (torus 3 N).Paths k) x.2 (reduceSite (N := N) x.1)
  rw [mul_one] at e
  exact e.trans (mul_one _)

omit [NeZero k] in
theorem update_inside (b : Block k) (w : Config k) (hN : 2*m < N)
    {x z : Point} (hx : x ∈ box m) (hz : z ∈ box m) :
    read (spacetimeShift (-z) (periodic (originMove N b) * spacetimeShift z w)) x =
    read (pin z b * w) x := by
  simp only [read_shift,read_mul,read_pin,← sub_eq_add_neg,sub_add_cancel,periodic_origin_read,
    near_origin hN hx hz]

theorem volume_update (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (hN : 2 < N) (z : Point) (b : Block k) (F : Config k → ℝ) (hf : Continuous F) :
    expect (volume k hb.le N) (fun w => Real.exp (-(β * energy (roots z) w)) *
      F (spacetimeShift (-z) (periodic (originMove N b) * spacetimeShift z w))) =
    expect (volume k hb.le N) (fun w => Real.exp (-(β * energy (roots z) w)) * F w) := by
  have e (w : Config k) : spacetimeShift (-z) (spacetimeShift z w) = w := by
    apply read_ext
    intro x
    simp [read_shift]
  have h := volume_remove hb.le (centers_small hN) b (fun w => F (spacetimeShift (-z) w)) (by fun_prop)
  have ht (A : Config k → ℝ) (ha : Continuous A) :
      expect (volume k hb.le N) A = expect (volume k hb.le N) (fun w => A (spacetimeShift z w)) :=
    (spacetime (volume_massive hk hb hw (by omega)) (fun a _ h => volume_spatial hb a h)
      z.1 z.2 A ha).symm
  rw [ht _ (by fun_prop),ht (fun w => Real.exp (-(β * energy (roots 0) w)) *
    F (spacetimeShift (-z) w)) (by fun_prop)] at h
  simp only [energy_shift,e] at h
  exact h

end YangMills.OS.SpatialGraph.Thermo
