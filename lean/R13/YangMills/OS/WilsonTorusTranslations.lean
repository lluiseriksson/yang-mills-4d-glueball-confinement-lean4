import YangMills.OS.DenseTranslations
import YangMills.OS.WilsonSpatialTorus

/-!
# Geometric translations of the periodic Wilson transfer

A test at a link reads the link displaced by +a. We permute the independent
positive links, carrying the endpoints, vertex gauges and faces with them.
The Perron vector is determined by the fixed line and positivity.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph.Torus
open MeasureTheory Slice
open scoped RealInnerProductSpace WilsonCylinder Fin.CommRing

variable {d N k : ℕ} [NeZero N]

def site (a : Fin d → ℤ) (x : FinBox d N) : FinBox d N :=
  fun i => x i + (a i : Fin N)

theorem site_zero (x : FinBox d N) : site 0 x = x := by
  ext i
  simp [site]

theorem site_add (a b : Fin d → ℤ) (x : FinBox d N) :
    site (a+b) x = site a (site b x) := by
  funext i
  simp only [site, Pi.add_apply, Int.cast_add]
  ac_rfl

theorem site_shift (a : Fin d → ℤ) (x : FinBox d N) (i : Fin d) :
    site a (x.shift i) = (site a x).shift i := by
  have h (u : FinBox d N) : u.shift i i = u i + 1 := by
    apply Fin.ext
    simp only [FinBox.shift, if_true, Fin.val_add]
    change _ = ((u i).val + 1 % N) % N
    rw [Nat.add_mod_mod]
  funext j
  by_cases hj : j = i
  · subst j
    rw [h]
    change x.shift i i + _ = (x i + _) + _
    rw [h, add_right_comm]
  · simp [site, FinBox.shift, hj]

def edge (a : Fin d → ℤ) (e : PosEdge d N) : PosEdge d N :=
  ⟨{ e.val with source := site a e.val.source }, e.property⟩

theorem edge_zero (e : PosEdge d N) : edge 0 e = e := by
  simp [edge, site_zero]

theorem edge_add (a b : Fin d → ℤ) (e : PosEdge d N) :
    edge (a+b) e = edge a (edge b e) := by
  simp [edge, site_add]

def edges (a : Fin d → ℤ) : Equiv.Perm (PosEdge d N) where
  toFun := edge a
  invFun := edge (-a)
  left_inv e := by rw [← edge_add, neg_add_cancel, edge_zero]
  right_inv e := by rw [← edge_add, add_neg_cancel, edge_zero]

def face (a : Fin d → ℤ) (p : ConcretePlaquette d N) : ConcretePlaquette d N :=
  { p with site := site a p.site }

def faces (a : Fin d → ℤ) : Equiv.Perm (ConcretePlaquette d N) where
  toFun := face a
  invFun := face (-a)
  left_inv p := by simp [face, ← site_add, site_zero]
  right_inv p := by simp [face, ← site_add, site_zero]

def links (a : Fin d → ℤ) (x : (torus d N).Links k) : (torus d N).Links k := fun e => x (edge a e)

theorem links_gauge (a : Fin d → ℤ) (u : (torus d N).Frame k) (x : (torus d N).Links k) :
    links a ((torus d N).gauge u x) = (torus d N).gauge (u ∘ site a) (links a x) := by
  funext e
  change u (site a e.val.source) * x (edge a e) * (u ((site a e.val.source).shift e.val.dir))⁻¹ =
    _ * _ * (u (site a (e.val.source.shift e.val.dir)))⁻¹
  rw [site_shift]
  rfl

theorem hol_links (a : Fin d → ℤ) (x : (torus d N).Links k) (p : ConcretePlaquette d N) :
    (torus d N).hol (links a x) ((torus d N).word p) = (torus d N).hol x ((torus d N).word (face a p)) := by
  simp only [torus, rectangle, hol, links, edge, face, ConcretePlaquette.edges,
    ConcreteEdge.pos, site_shift]

variable [NeZero k]

theorem potential_links (a : Fin d → ℤ) (x : (torus d N).Links k) :
    (torus d N).potential k (links a x) = (torus d N).potential k x := by
  rw [potential_apply, potential_apply]
  simp_rw [hol_links]
  exact Equiv.sum_comp (faces (N := N) a) (fun p => traceProbe k ((torus d N).hol x ((torus d N).word p)))

theorem wilson_links (a : Fin d → ℤ) (β : ℝ) (x y : (torus d N).Links k) :
    (torus d N).wilson k β (links a x, links a y) = (torus d N).wilson k β (x,y) := by
  rw [wilson_eq, wilson_eq, potential_links, potential_links]
  have h : (∑ e, traceProbe k (links a x e * (links a y e)⁻¹)) =
      ∑ e, traceProbe k (x e * (y e)⁻¹) :=
    Equiv.sum_comp (edges (N := N) a) (fun e => traceProbe k (x e * (y e)⁻¹))
  rw [h]

theorem integral_links (a : Fin d → ℤ) (f : (torus d N).Links k → ℝ) :
    (∫ x, f (links a x) ∂(torus d N).μ k) = ∫ x, f x ∂(torus d N).μ k := by
  let e := (edges (N := N) a).symm
  let P := MeasurableEquiv.piCongrLeft (fun _ : PosEdge d N => Color k) e
  have he (x : (torus d N).Links k) : links a x = P x := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : PosEdge d N => Color k) e x (e.symm j)
    rw [e.apply_symm_apply] at h
    exact h.symm
  simp_rw [he]
  exact (measurePreserving_piCongrLeft (fun _ : PosEdge d N => sunHaarProb k) e).integral_comp
    P.measurableEmbedding f

def pull (a : Fin d → ℤ) : (torus d N).invariant k →ₗ[ℝ] (torus d N).invariant k where
  toFun f := ⟨⟨fun x => f.val (links a x),
    f.val.continuous.comp (continuous_pi fun e => continuous_apply (edge a e))⟩,
    fun u x => (congrArg f.val (links_gauge a u x)).trans (f.property _ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero k] in
theorem pull_apply (a : Fin d → ℤ) (f : (torus d N).invariant k) (x : (torus d N).Links k) :
    (pull a f).val x = f.val (links a x) := rfl

abbrev vec (d N k : ℕ) [NeZero N] [NeZero k] := state ((torus d N).μ k) ((torus d N).invariant k)

def translations (d N k : ℕ) [NeZero N] [NeZero k] :
    DenseTranslations (vec d N k) (Fin d → ℤ) where
  dense := state_dense _ _
  act := pull
  zero f := Subtype.ext (ContinuousMap.ext fun x => by
    rw [pull_apply, show links 0 x = x by funext e; exact congrArg x (edge_zero e)])
  add a b f := Subtype.ext (ContinuousMap.ext fun x => by
    simp only [pull_apply]
    exact congrArg f.val (funext fun e => congrArg x (edge_add a b e)))
  norm a f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, vec, state_inner, state_inner]
    exact integral_links a (fun x => f.val x * f.val x)

abbrev V (a : Fin d → ℤ) : (torus d N).Hilbert k ≃ₗᵢ[ℝ] (torus d N).Hilbert k := (translations d N k).V a

theorem V_vec (a : Fin d → ℤ) (f : (torus d N).invariant k) :
    V a (vec d N k f) = vec d N k (pull a f) :=
  (translations d N k).V_apply a f

theorem V_zero (v : (torus d N).Hilbert k) : V 0 v = v := (translations d N k).op_zero v

theorem V_add (a b : Fin d → ℤ) (v : (torus d N).Hilbert k) :
    V (a+b) v = V a (V b v) := (translations d N k).op_add a b v

variable {β : ℝ}

set_option maxHeartbeats 600000 in
theorem V_transfer (hb : 0 ≤ β) (a : Fin d → ℤ) (v : (torus d N).Hilbert k) :
    (torus d N).transfer k hb (V a v) = V a ((torus d N).transfer k hb v) := by
  let R := (torus d N).ground k hb
  refine (state_dense ((torus d N).μ k) ((torus d N).invariant k)).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  change R.transfer (V a (vec d N k f)) = V a (R.transfer (vec d N k f))
  have tr (g : (torus d N).invariant k) : R.transfer (vec d N k g) = vec d N k (R.act g) :=
    R.transfer_state g
  rw [V_vec, tr, tr, V_vec]
  apply congrArg (vec d N k)
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change step ((torus d N).μ k) R.normalized (pull a f).val x =
    step ((torus d N).μ k) R.normalized f.val (links a x)
  rw [step_apply, step_apply,
    ← integral_links a (fun y => R.normalized (links a x,y) * f.val y)]
  simp only [pull_apply, Ground.normalized, ContinuousMap.smul_apply, wilson_links]

theorem V_vacuum (hb : 0 < β) (a : Fin d → ℤ) :
    V a ((torus d N).vacuum k hb.le) = (torus d N).vacuum k hb.le := by
  let R := (torus d N).ground k hb.le
  let v := V a R.vacuum
  have e : v = ⟪R.vacuum,v⟫ • R.vacuum :=
    (((torus d N).sun_graph_gap k hb).fixed v).mp ((V_transfer hb.le a _).trans
      (congrArg (V a) R.vacuum_transfer.fix))
  have hp : 0 ≤ ⟪R.vacuum,v⟫ := by
    change 0 ≤ ⟪vec d N k R.ψ, V a (vec d N k R.ψ)⟫
    rw [V_vec, vec, state_inner]
    exact integral_nonneg fun x => mul_nonneg (R.pos x).le (R.pos (links a x)).le
  have h := congrArg norm e
  rw [show ‖v‖ = 1 from ((V a).norm_map _).trans R.unit,
    norm_smul, R.vacuum_transfer.unit, mul_one, Real.norm_of_nonneg hp] at h
  exact e.trans (by rw [← h, one_smul])

end YangMills.OS.SpatialGraph.Torus
