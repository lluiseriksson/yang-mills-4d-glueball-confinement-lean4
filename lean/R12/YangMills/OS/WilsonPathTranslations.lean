import YangMills.OS.WilsonReflectionLaw

/-! # Spatial translations on Wilson windows, including all temporal links -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Torus
open MeasureTheory Slice WilsonSlab TwoSided Filter Topology
open scoped WilsonCylinder Fin.CommRing
set_option synthInstance.maxSize 4096

variable {N k : ℕ} [NeZero N] [NeZero k] {β : ℝ} (a : Lattice 3)

def frames (u : (torus 3 N).Frame k) : (torus 3 N).Frame k := fun i => u (site a i)

def shiftPath (w : (torus 3 N).Paths k) : (torus 3 N).Paths k :=
  (fun t => links a (w.1 t), fun t => frames a (w.2 t))

omit [NeZero k] in
@[fun_prop] theorem continuous_shiftPath : Continuous (shiftPath (N := N) (k := k) a) := by
  unfold shiftPath links frames
  fun_prop

def onHistory (m : ℕ) (p : (torus 3 N).History k m) : (torus 3 N).History k m :=
  (links a p.1,fun i => (frames a (p.2 i).1, links a (p.2 i).2))

theorem haar_reindex {I : Type} [Fintype I] (e : Equiv.Perm I) :
    MeasurePreserving (fun u i => u (e i)) (vertexHaar I k) (vertexHaar I k) := by
  let P := MeasurableEquiv.piCongrLeft (fun _ : I => Color k) e.symm
  have he : (fun (u : I → Color k) i => u (e i)) = P := by
    funext u i
    have h := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : I => Color k) e.symm u (e i)
    rw [e.symm_apply_apply] at h
    exact h.symm
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ : I => sunHaarProb k) e.symm

theorem onHistory_preserving (m : ℕ) :
    MeasurePreserving (onHistory a m) ((torus 3 N).pathHaar k m) ((torus 3 N).pathHaar k m) := by
  let s : Equiv.Perm (FinBox 3 N) := ⟨site a, site (-a),
    fun i => by rw [← site_add,neg_add_cancel,site_zero],
    fun i => by rw [← site_add,add_neg_cancel,site_zero]⟩
  have hl : MeasurePreserving (links a) ((torus 3 N).μ k) ((torus 3 N).μ k) := haar_reindex (edges a)
  have hu : MeasurePreserving (frames a) (vertexHaar (torus 3 N).V k) (vertexHaar (torus 3 N).V k) :=
    haar_reindex s
  exact hl.prod (measurePreserving_pi
    (fun _ : Fin m => (vertexHaar (torus 3 N).V k).prod ((torus 3 N).μ k))
    (fun _ : Fin m => (vertexHaar (torus 3 N).V k).prod ((torus 3 N).μ k))
    (f := fun _ => Prod.map (frames a) (links a)) (fun _ => hu.prod hl))

theorem psi_links (hb : 0 < β) (x : (torus 3 N).Links k) :
    ((torus 3 N).ground k hb.le).ψ.val (links a x) = ((torus 3 N).ground k hb.le).ψ.val x := by
  let f := ((torus 3 N).ground k hb.le).ψ
  have h : vec 3 N k (pull a f) = vec 3 N k f := (V_vec a f).symm.trans (V_vacuum hb a)
  have hi : inc ((torus 3 N).μ k) (pull a f).val = inc ((torus 3 N).μ k) f.val := congrArg Subtype.val h
  exact DFunLike.congr_fun (ContinuousMap.toLp_injective ((torus 3 N).μ k) (𝕜 := ℝ) hi) x

theorem log_shift (β : ℝ) (x : (torus 3 N).Links k) (u : (torus 3 N).Frame k) (y : (torus 3 N).Links k) :
    (torus 3 N).layerLog β (links a x) (frames a u,links a y) = (torus 3 N).layerLog β x (u,y) := by
  apply Real.exp_injective
  simp only [layerLog, wilson_frame]
  change (torus 3 N).wilson k β (links a x,(torus 3 N).gauge (u ∘ site a) (links a y)) = _
  rw [← links_gauge,wilson_links]

theorem vacuumLog_shift (hb : 0 < β) (m : ℕ) (p : (torus 3 N).History k m) :
    (torus 3 N).vacuumLog hb.le m (onHistory a m p) = (torus 3 N).vacuumLog hb.le m p := by
  have h (n : ℕ) (q : (torus 3 N).History k n) :
      (torus 3 N).pathLog β n (onHistory a n q) = (torus 3 N).pathLog β n q ∧
      (torus 3 N).last n (onHistory a n q) = links a ((torus 3 N).last n q) := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [pathLog,pathLog,last,last,show (torus 3 N).tail (onHistory a (n+1) q) =
        onHistory a n ((torus 3 N).tail q) from rfl, (ih _).1, (ih _).2]
      exact ⟨congrArg (· + _) (log_shift a β q.1 (q.2 0).1 (q.2 0).2),rfl⟩
  rw [vacuumLog,vacuumLog,(h m p).1,(h m p).2,psi_links a hb]
  rw [show (onHistory a m p).1 = links a p.1 from rfl,psi_links a hb]

omit [NeZero k] in
theorem forward_shift (m : ℕ) (p : (torus 3 N).History k m) :
    (torus 3 N).forward m (onHistory a m p) = shiftPath a ((torus 3 N).forward m p) := by
  apply Prod.ext <;> funext t <;> cases t with
  | ofNat i =>
    first
    | change (pad _ i).1 = frames a (pad _ i).1
      by_cases h : i < m <;> simp only [pad,h,↓reduceDIte] <;> rfl
    | cases i with
      | zero => rfl
      | succ i =>
        change (pad _ i).2 = links a (pad _ i).2
        by_cases h : i < m <;> simp only [pad,h,↓reduceDIte] <;> rfl
  | negSucc i => rfl

theorem gibbs_shift (hb : 0 < β) (m : ℕ) {F : (torus 3 N).History k m → ℝ} (hf : Continuous F) :
    (∫ p, F (onHistory a m p) ∂(torus 3 N).pathGibbs k hb.le m) =
      ∫ p, F p ∂(torus 3 N).pathGibbs k hb.le m := by
  let ν := (torus 3 N).pathHaar k m
  let W := (torus 3 N).vacuumLog (k := k) hb.le m
  let f (p : (torus 3 N).History k m) := (Real.exp (W p) / ∫ q, Real.exp (W q) ∂ν) • F p
  have hc : Continuous f := (((torus 3 N).vacuumLog_continuous k hb.le m).rexp.div_const _).smul hf
  have hp := onHistory_preserving (N := N) (k := k) a m
  have he : (∫ p, f (onHistory a m p) ∂ν) = ∫ p, f p ∂ν :=
    (integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ p, f p ∂μ) hp.map_eq)
  rw [pathGibbs,integral_tilted,integral_tilted]
  simpa only [f,W,ν,vacuumLog_shift a hb] using he

theorem spatial (hb : 0 < β) {μ : ProbabilityMeasure ((torus 3 N).Paths k)}
    (h : (torus 3 N).Stationary hb.le μ) {F : (torus 3 N).Paths k → ℝ} (hf : Continuous F) :
    expect μ (fun w => F (shiftPath a w)) = expect μ F := by
  have hc : Continuous (fun w => F (shiftPath a w)) := hf.comp (continuous_shiftPath a)
  refine tendsto_nhds_unique (h.windows 0 0 hc) ((h.windows 0 0 hf).congr' ?_)
  filter_upwards [] with m
  rw [(torus 3 N).cut_path hb.le _ _ F hf,(torus 3 N).cut_path hb.le _ _ _ hc]
  have e := gibbs_shift a hb (m+0+(m+0))
    (F := fun p => F (move (↑(m+0)) ((torus 3 N).forward _ p))) (by fun_prop)
  simp_rw [forward_shift] at e
  exact e.symm

end YangMills.OS.SpatialGraph.Torus
