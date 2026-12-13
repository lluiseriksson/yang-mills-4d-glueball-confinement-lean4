import YangMills.OS.WilsonPathTranslations

/-!
# Periodic Wilson laws on a common ℤ³ × ℤ link space

At each time we store the spatial positive links (site, direction) and the
outgoing temporal links (site). All spatial coordinates are reduced modulo
N before lookup. There is no time period.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Torus
open scoped WilsonCylinder Fin.CommRing
set_option synthInstance.maxSize 4096

abbrev Positive (k : ℕ) := Half (Space k) (TimeLinks k)
abbrev Test (k : ℕ) := C(Positive k, ℝ)

variable {N k : ℕ} [NeZero N] [NeZero k] {β : ℝ}

def reduceSite (N : ℕ) [NeZero N] (x : Lattice 3) : FinBox 3 N := fun i => (x i : Fin N)

def reduceEdge (N : ℕ) [NeZero N] (e : Lattice 3 × Fin 3) : PosEdge 3 N :=
  ⟨⟨reduceSite N e.1,e.2,true⟩,rfl⟩

def periodic (w : (torus 3 N).Paths k) : Config k :=
  (fun t e => w.1 t (reduceEdge N e),fun t x => w.2 t (reduceSite N x))

omit [NeZero k] in
@[fun_prop] theorem continuous_periodic :
    Continuous (periodic (N := N) (k := k)) := by
  unfold periodic
  fun_prop

omit [NeZero k] in
theorem periodic_shift (a : Lattice 3) (w : (torus 3 N).Paths k) :
    periodic (shiftPath a w) = translate a (periodic w) := by
  have he (x : Lattice 3) : site a (reduceSite N x) = reduceSite N (x+a) := by
    funext i
    simp [site, reduceSite]
  simp only [periodic,shiftPath,translate,links,frames,reduceEdge,edge,he]

def periodicHalf (p : (torus 3 N).Rays k) : Positive k :=
  (fun e => p.1 (reduceEdge N e), fun n =>
    (fun x => (p.2 n).1 (reduceSite N x),fun e => (p.2 n).2 (reduceEdge N e)))

omit [NeZero k] in
@[fun_prop] theorem continuous_periodicHalf :
    Continuous (periodicHalf (N := N) (k := k)) := by
  unfold periodicHalf
  fun_prop

omit [NeZero k] in
theorem periodic_delay (p : (torus 3 N).Rays k) (n : ℕ) :
    periodicHalf (delay n p) = delay n (periodicHalf p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [delay_succ,delay_succ,ih]; rfl

def torusLaw (k : ℕ) [NeZero k] (hb : 0 ≤ β) (N : ℕ) [NeZero N] :
    ProbabilityMeasure ((torus 3 N).Paths k) :=
  Classical.choose ((torus 3 N).stationary_exists hb k)

theorem torusLaw_stationary (hb : 0 ≤ β) :
    (torus 3 N).Stationary hb (torusLaw k hb N) :=
  Classical.choose_spec ((torus 3 N).stationary_exists hb k)

def volume (k : ℕ) [NeZero k] (hb : 0 ≤ β) (N : ℕ) [NeZero N] :
    ProbabilityMeasure (Config k) :=
  ProbabilityMeasure.map (torusLaw k hb N) continuous_periodic.measurable.aemeasurable

theorem volume_expect (hb : 0 ≤ β) {F : Config k → ℝ} (hf : Continuous F) :
    expect (volume k hb N) F = expect (torusLaw k hb N) (fun w => F (periodic w)) :=
  expect_map _ continuous_periodic hf

/-- An observable supported in [-l,r] has exactly the original finite path
expectation with both Perron end factors. -/
theorem volume_window (hb : 0 ≤ β) (l r : ℕ) (F : Config k → ℝ) (hf : Continuous F)
    (hloc : ∀ w, F (crop l r w) = F w) :
    expect (volume k hb N) F = ∫ p,
      F (periodic (move l ((torus 3 N).forward (r+l) p))) ∂(torus 3 N).pathGibbs k hb (r+l) := by
  have ht (w : (torus 3 N).Paths k) : periodic (crop l r w) = crop l r (periodic w) := by
    apply Prod.ext
    · funext t e
      cases t with
      | ofNat i =>
        cases i with
        | zero => rfl
        | succ i =>
          change (trim r (future w).2 i).2 (reduceEdge N e) =
            (trim r (future (periodic w)).2 i).2 e
          by_cases h : i < r <;> simp only [trim,pad,h,↓reduceDIte] <;> rfl
      | negSucc i =>
        change (trim l (past w).2 i).2 (reduceEdge N e) =
          (trim l (past (periodic w)).2 i).2 e
        by_cases h : i < l <;> simp only [trim,pad,h,↓reduceDIte] <;> rfl
    · funext t x
      cases t with
      | ofNat i =>
        change (trim r (future w).2 i).1 (reduceSite N x) =
          (trim r (future (periodic w)).2 i).1 x
        by_cases h : i < r <;> simp only [trim,pad,h,↓reduceDIte] <;> rfl
      | negSucc i =>
        change ((trim l (past w).2 i).1 (reduceSite N x))⁻¹ =
          ((trim l (past (periodic w)).2 i).1 x)⁻¹
        by_cases h : i < l <;> simp only [trim,pad,h,↓reduceDIte] <;> rfl
  have hc : Continuous (fun w : (torus 3 N).Paths k => F (periodic w)) := hf.comp continuous_periodic
  have he := torusLaw_stationary (k := k) (N := N) hb l r _ hc
  simp_rw [ht,hloc] at he
  exact (volume_expect hb hf).trans (he.trans ((torus 3 N).cut_path hb l r _ hc))

theorem volume_spatial (hb : 0 < β) (a : Lattice 3) {F : Config k → ℝ} (hf : Continuous F) :
    expect (volume k hb.le N) (fun w => F (translate a w)) = expect (volume k hb.le N) F := by
  rw [volume_expect hb.le (F := fun w => F (translate a w)) (by fun_prop),volume_expect hb.le hf]
  simp_rw [← periodic_shift]
  exact Torus.spatial a hb (torusLaw_stationary _) (F := fun w => F (periodic w)) (by fun_prop)

theorem volume_massive (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4)
    (hN : 2 ≤ N) : Massive (volume k hb.le N) := by
  have hm := Stationary.massive hb (torusLaw_stationary (k := k) (N := N) hb.le)
    ((sun_3d_spatial_os hk hb hw).2 N hN).1.bound
  let test (f : Test k) : C((torus 3 N).Rays k,ℝ) :=
    ⟨fun p => f (periodicHalf p),by fun_prop⟩
  have he (f g : Test k) (n : ℕ) :
      reflected (volume k hb.le N) f g n = reflected (torusLaw k hb.le N) (test f) (test g) n := by
    unfold reflected
    rw [volume_expect hb.le (F := fun w => f (past w) * g (delay n (future w))) (by fun_prop)]
    simp only [test,ContinuousMap.coe_mk,periodic_delay]
    rfl
  have hc (f : Test k) (n : ℕ) :
      connected (volume k hb.le N) f n = connected (torusLaw k hb.le N) (test f) n := by
    rw [connected,he,connected,mean,volume_expect hb.le (F := fun w => f (future w)) (by fun_prop)]
    rfl
  constructor
  · intro F hf
    rw [volume_expect hb.le (F := fun w => F (move 1 w)) (by fun_prop),volume_expect hb.le hf]
    exact hm.time (fun w => F (periodic w)) (by fun_prop)
  · intro f g
    rw [he,he,hm.symm]
  · intro f n
    rw [hc,hc]
    exact hm.bounds _ _

end YangMills.OS.SpatialGraph.Thermo
