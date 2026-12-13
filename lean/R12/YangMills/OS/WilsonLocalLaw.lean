import YangMills.OS.WilsonTorusAction

/-! # A local Wilson identity for every weak thermodynamic limit

At finite side a change at the origin also acts on all its periodic
images. The multiplier tends in the product topology to a single-site
multiplier. Joint continuity on compact spaces handles general tests.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder Fin.CommRing
set_option synthInstance.maxSize 4096

variable {N k : ℕ} [NeZero N] [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

theorem centers_inj (hφ : StrictMono φ) :
    ∀ᶠ i in atTop, Set.InjOn (fun d => reduceSite (φ i+2) (-d)) spatialSteps := by
  suffices ∀ᶠ i in atTop, ∀ x ∈ spatialSteps, ∀ y ∈ spatialSteps,
      reduceSite (φ i+2) (-x) = reduceSite (φ i+2) (-y) → x = y from
    this.mono fun _ h _ hx _ hy => h _ hx _ hy
  refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ => ?_
  by_cases he : x = y
  · exact Eventually.of_forall fun _ _ => he
  filter_upwards [eventually_distinct hφ (sub_ne_zero.mpr (show -x ≠ -y from fun h => he (neg_injective h)))] with i hi
  intro h
  apply False.elim
  apply hi
  funext j
  change ((((-x) j - (-y) j : ℤ) : Fin (φ i+2))) = 0
  rw [Int.cast_sub,sub_eq_zero]
  exact congrFun h j

omit [NeZero k] in
theorem periodic_move_tendsto (hφ : StrictMono φ) (b : Block k) :
    Tendsto (fun i => periodic (originMove (φ i+2) b)) atTop (𝓝 (pin 0 b)) := by
  have he (z : Point) : ∀ᶠ i in atTop,
      read (periodic (originMove (φ i+2) b)) z = read (pin 0 b) z := by
    have H : ∀ᶠ i in atTop, reduceSite (φ i+2) z.1 = 0 ↔ z.1 = 0 := by
      by_cases h : z.1 = 0
      · exact Eventually.of_forall fun i => iff_of_true (by rw [h]; ext; simp [reduceSite]) h
      · exact (eventually_distinct hφ h).mono fun _ hn => iff_of_false hn h
    filter_upwards [H] with i hi
    have e := torusRead_move b (1 : (torus 3 (φ i+2)).Paths k) z.2 (reduceSite (φ i+2) z.1)
    simp only [mul_one,hi] at e
    have hz : z = 0 ↔ z.2 = 0 ∧ z.1 = 0 := by rw [Prod.ext_iff,and_comm]; rfl
    simp only [read_pin,hz]
    exact e.trans (mul_one _)
  apply Continuous.tendsto continuous_assemble _ |>.comp
    (tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr' ((he z).mono fun _ h => h.symm))

theorem varying_expect {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [TopologicalSpace Y] {ν : ℕ → ProbabilityMeasure X}
    {ρ : ProbabilityMeasure X} {v : ℕ → Y} {y : Y}
    (hν : Tendsto ν atTop (𝓝 ρ)) (hv : Tendsto v atTop (𝓝 y))
    (F : C(Y × X,ℝ)) :
    Tendsto (fun i => expect (ν i) (F.curry (v i))) atTop (𝓝 (expect ρ (F.curry y))) := by
  have ht := (F.curry.continuous.tendsto y).comp hv
  have hn := (ht.sub_const (F.curry y)).norm
  rw [sub_self,norm_zero] at hn
  have hd : Tendsto (fun i => expect (ν i) (F.curry (v i)) - expect (ν i) (F.curry y))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) hn
    unfold expect
    rw [← integral_sub (test_integrable (F.curry (v i)).continuous)
      (test_integrable (F.curry y).continuous)]
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := (ν i : Measure X)) (f := fun x => F.curry (v i) x - F.curry y x)
      (Filter.Eventually.of_forall fun x => (F.curry (v i) - F.curry y).norm_coe_le_norm x)
  simpa only [sub_add_cancel,zero_add] using hd.add (weak_expect hν (F.curry y).continuous)

theorem volume_remove (h : 0 ≤ β) (hi : Set.InjOn (fun d => reduceSite N (-d)) spatialSteps)
    (b : Block k) (F : Config k → ℝ) (hf : Continuous F) :
    expect (volume k h N) (fun w => Real.exp (-(β * energy (roots 0) w)) *
      F (periodic (originMove N b) * w)) =
    expect (volume k h N) (fun w => Real.exp (-(β * energy (roots 0) w)) * F w) := by
  let G := torus 3 N
  let D (w : G.Paths k) := G.adjacent β w - β * energy (roots 0) (periodic w)
  let H (w : G.Paths k) := Real.exp (D w) * F (periodic w)
  have hc : Continuous H := by unfold H D; fun_prop
  have e (w : G.Paths k) (a : ℝ) :
      Real.exp (-G.adjacent β w) * (Real.exp (D w) * a) =
      Real.exp (-(β * energy (roots 0) (periodic w))) * a := by
    rw [← mul_assoc,← Real.exp_add]
    unfold D
    congr 2
    ring
  have eq (w : G.Paths k) : D (originMove N b * w) = D w := adjacent_change β b w hi
  have ht := (torusLaw_stationary h).middle (originLinks N b) (originFrame N b) H hc
  change expect _ (fun w => Real.exp (-G.adjacent β w) * H (originMove N b * w)) =
    expect _ (fun w => Real.exp (-G.adjacent β w) * H w) at ht
  simp only [H,eq,e] at ht
  rw [volume_expect h (F := fun w => Real.exp (-(β * energy (roots 0) w)) *
      F (periodic (originMove N b) * w)) (by fun_prop),
    volume_expect h (F := fun w => Real.exp (-(β * energy (roots 0) w)) * F w) (by fun_prop)]
  exact ht

theorem Limit.remove_origin (L : Limit hb φ μ) (b : Block k) (F : Config k → ℝ) (hf : Continuous F) :
    expect μ (fun w => Real.exp (-(β * energy (roots 0) w)) * F (pin 0 b * w)) =
    expect μ (fun w => Real.exp (-(β * energy (roots 0) w)) * F w) := by
  let H : C(Config k × Config k,ℝ) :=
    ⟨fun p => Real.exp (-(β * energy (roots 0) p.2)) * F (p.1 * p.2),by fun_prop⟩
  apply tendsto_nhds_unique (varying_expect L.weak (periodic_move_tendsto L.increasing b) H)
  exact (L.correlation (fun w => Real.exp (-(β * energy (roots 0) w)) * F w)
    (by fun_prop)).congr' ((centers_inj L.increasing).mono fun i hi =>
      (volume_remove hb.le hi b F hf).symm)

theorem Limit.localLaw (L : Limit hb φ μ) : LocalLaw β μ := by
  intro z b F hf
  have e (w : Config k) : spacetimeShift (-z) (spacetimeShift z w) = w := by
    apply read_ext
    intro x
    simp [read_shift]
  have g (w : Config k) : spacetimeShift (-z) (pin 0 b * spacetimeShift z w) = pin z b * w := by
    apply read_ext
    intro x
    simp only [read_shift,read_mul,read_pin,← sub_eq_add_neg,sub_eq_zero,sub_add_cancel]
  have h := L.remove_origin b (fun w => F (spacetimeShift (-z) w)) (by fun_prop)
  have ht (A : Config k → ℝ) (ha : Continuous A) :
      expect μ A = expect μ (fun w => A (spacetimeShift z w)) := (L.translations _ _ A ha).symm
  rw [ht _ (by fun_prop),ht (fun w => Real.exp (-(β * energy (roots 0) w)) *
    F (spacetimeShift (-z) w)) (by fun_prop)] at h
  simp only [energy_shift,e,g] at h
  exact h

end YangMills.OS.SpatialGraph.Thermo
