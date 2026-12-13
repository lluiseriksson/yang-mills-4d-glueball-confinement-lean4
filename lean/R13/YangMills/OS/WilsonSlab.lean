import YangMills.OS.WilsonCylinderOS

/-!
# Reflection at a general finite SU(k) Wilson time cut

X is one half, including its boundary links. Any continuous log weight
inside each half is allowed. Across the cut there is one temporal link per
vertex and one oriented Wilson square per spatial edge. The two halves are
reflected copies. Haar invariance inserts a second vertex frame, giving a
Gram pairing on the enlarged half. This does not require independent
plaquettes, a gauge condition on the tests, or any positivity hypothesis.
-/

noncomputable section
namespace YangMills.OS.WilsonSlab
open MeasureTheory Slice WilsonCylinder
open scoped RealInnerProductSpace
section Frames
variable {X G : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [Group G] [MeasurableMul G]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Each cut transporter b is the relative frame between a and a b.
The extra Haar integration has mass one. -/
theorem insert_frame (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (H : Kernel (X × G))
    (h : ∀ x y a b, H ((x,a),(y,a*b)) = H ((x,1),(y,b))) :
    (∫ p, H ((p.1.1,1),(p.1.2,p.2)) ∂(μ.prod μ).prod ν) =
      ∫ p, H p ∂(μ.prod ν).prod (μ.prod ν) := by
  have hi : Integrable (fun p : (X × X) × G => H ((p.1.1,1),(p.1.2,p.2))) ((μ.prod μ).prod ν) :=
    test_integrable (by fun_prop)
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left,
    integral_prod _ (test_integrable H.continuous),
    integral_prod _ (test_integrable H.continuous).integral_prod_left]
  apply integral_congr_ae
  filter_upwards [] with x
  have he (a : G) : (∫ p, H ((x,a),p) ∂μ.prod ν) =
      ∫ y, ∫ b, H ((x,1),(y,b)) ∂ν ∂μ := by
    rw [integral_prod _ (test_integrable (by fun_prop))]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [← integral_mul_left_eq_self (fun b => H ((x,a),(y,b))) a]
    simp_rw [h]
  simp_rw [he]
  simp

end Frames

variable {X V E : Type} {k : ℕ}

abbrev Config (X V : Type) (k : ℕ) := (X × X) × (V → Color k)

/-- Swap the time halves and reverse every crossing link. -/
def reflect (p : Config X V k) : Config X V k := (p.1.swap, p.2⁻¹)

theorem reflect_twice (p : Config X V k) : reflect (reflect p) = p := by
  simp [reflect]

variable [TopologicalSpace X] (s d : E → V) (U : E → C(X, Color k)) (W : C(X, ℝ))

/-- Lower spatial link, forward transporter at its destination, backward
upper link and backward transporter at the source. -/
def square (p : Config X V k) (e : E) : Color k :=
  U e p.1.1 * p.2 (d e) * (U e p.1.2)⁻¹ * (p.2 (s e))⁻¹

theorem square_holonomy (p : Config X V k) (e : E) :
    square s d U p e = WilsonSquare.holonomy
      ![U e p.1.1, p.2 (d e), U e p.1.2, p.2 (s e)] := rfl

theorem square_reflect (p : Config X V k) (e : E) :
    square s d U (reflect p) e =
      (p.2 (s e))⁻¹ * (square s d U p e)⁻¹ * p.2 (s e) := by
  simp [square, reflect, mul_assoc]

variable [Fintype E] [NeZero k]

def logWeight (β : ℝ) (p : Config X V k) : ℝ :=
  W p.1.1 + W p.1.2 + β * ∑ e, traceProbe k (square s d U p e)

theorem logWeight_continuous (β : ℝ) : Continuous (logWeight s d U W β) := by
  unfold logWeight
  refine Continuous.add (by fun_prop) (continuous_const.mul
    (continuous_finset_sum _ (fun e _ => (traceProbe_continuous k).comp ?_)))
  unfold square
  fun_prop

theorem logWeight_reflect (β : ℝ) (p : Config X V k) :
    logWeight s d U W β (reflect p) = logWeight s d U W β p := by
  have inv (g : Color k) : traceProbe k g⁻¹ = traceProbe k g := by
    have h : fundamentalObservable k (1 * g⁻¹) = fundamentalObservable k (g * 1⁻¹) := by
      rw [← entry_dot, ← entry_dot]
      simp_rw [mul_comm (entry _ 1)]
    simpa [traceProbe] using congrArg (fun r : ℝ => r / k) h
  unfold logWeight
  congr 1
  · exact add_comm _ _
  · congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [square_reflect, traceProbe_cyclic]
    simp [← mul_assoc, inv]

def framed (e : E) : C(X × (V → Color k), Color k) :=
  ⟨fun p => p.2 (s e) * U e p.1 * (p.2 (d e))⁻¹, by fun_prop⟩

def coord (i : E × Coord k) : C(X × (V → Color k), ℝ) :=
  (entry i.2).comp (framed s d U i.1)

variable [CompactSpace X]

def crossing (β : ℝ) : Kernel (X × (V → Color k)) :=
  NormedSpace.exp (gram (β/k) (coord s d U))

theorem crossing_eq (β : ℝ) (x y : X) (a b : V → Color k) :
    crossing s d U β ((x,a),(y,a*b)) =
      Real.exp (β * ∑ e, traceProbe k (square s d U ((x,y),b) e)) := by
  rw [crossing, exp_apply, gram_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  change β / k * (∑ i, entry i (framed s d U e (x,a)) *
    entry i (framed s d U e (y,a*b))) = _
  rw [entry_dot]
  have he : framed s d U e (x,a) * (framed s d U e (y,a*b))⁻¹ =
      a (s e) * (square s d U ((x,y),b) e * (a (s e))⁻¹) := by
    simp only [framed, square, ContinuousMap.coe_mk, Pi.mul_apply]
    group
  rw [he, div_mul_eq_mul_div, mul_div_assoc]
  change β * traceProbe k _ = _
  rw [traceProbe_cyclic]
  simp

def liftTest (V : Type) (k : ℕ) (f : C(X, ℝ)) : C(X × (V → Color k), ℝ) :=
  ⟨fun p => Real.exp (W p.1) * f p.1, by fun_prop⟩

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [Fintype V] (μ : Measure X) [IsProbabilityMeasure μ]

abbrev haar (V : Type) [Fintype V] (k : ℕ) [NeZero k] :=
  (μ.prod μ).prod (vertexHaar V k)

def gibbs (β : ℝ) : Measure (Config X V k) :=
  (haar μ V k).tilted (logWeight s d U W β)

instance gibbs_probability (β : ℝ) : IsProbabilityMeasure (gibbs s d U W μ β) :=
  isProbabilityMeasure_tilted (test_integrable (logWeight_continuous s d U W β).rexp)

local instance colorInv (k : ℕ) [NeZero k] : Measure.IsInvInvariant (sunHaarProb k) where
  inv_eq_self := by
    letI : Measure.IsHaarMeasure (sunHaarProb k) := by unfold sunHaarProb; infer_instance
    let ν := (sunHaarProb k).inv
    haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
    have e := Measure.isMulInvariant_eq_smul_of_compactSpace ν (sunHaarProb k)
    have h : ν.haarScalarFactor (sunHaarProb k) = 1 := by
      simpa [ENNReal.smul_def] using
        (congrArg (fun m : Measure (Color k) => m Set.univ) e).symm
    rw [h] at e
    exact e.trans (by ext s; simp)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem haar_reflection (V : Type) [Fintype V] (k : ℕ) [NeZero k] :
    MeasurePreserving reflect (haar μ V k) (haar μ V k) := by
  change MeasurePreserving (Prod.map Prod.swap Inv.inv) _ _
  exact Measure.measurePreserving_swap.prod (Measure.measurePreserving_inv (vertexHaar V k))

omit [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem gibbs_reflection (β : ℝ) (F : Config X V k → ℂ) :
    (∫ p, F (reflect p) ∂gibbs s d U W μ β) = ∫ p, F p ∂gibbs s d U W μ β := by
  rw [gibbs, integral_tilted, integral_tilted]
  have h := (haar_reflection μ V k).integral_comp
    (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm (α := X) (β := X))
      (MeasurableEquiv.inv (V → Color k))).measurableEmbedding
    (fun p => (Real.exp (logWeight s d U W β p) /
      ∫ q, Real.exp (logWeight s d U W β q) ∂haar μ V k) • F p)
  simpa only [logWeight_reflect] using h

theorem pairing (β : ℝ) (f g : C(X, ℝ)) :
    (∫ p, f p.1.1 * g (reflect p).1.1 ∂gibbs s d U W μ β) =
    (∫ p, Real.exp (logWeight s d U W β p) ∂haar μ V k)⁻¹ *
      pair (μ.prod (vertexHaar V k)) (liftTest W V k f) (liftTest W V k g)
        (crossing s d U β) := by
  let H : Kernel (X × (V → Color k)) :=
    ⟨fun p => liftTest W V k f p.1 * liftTest W V k g p.2 * crossing s d U β p, by fun_prop⟩
  have h (x y : X) (a b : V → Color k) :
      H ((x,a),(y,a*b)) =
      Real.exp (logWeight s d U W β ((x,y),b)) * (f x * g y) := by
    simp only [H, ContinuousMap.coe_mk, crossing_eq, liftTest, logWeight, Real.exp_add]
    ring
  have he (x y : X) (b : V → Color k) :
      H ((x,1),(y,b)) =
      Real.exp (logWeight s d U W β ((x,y),b)) * (f x * g y) := by
    simpa only [one_mul] using h x y 1 b
  have hi := insert_frame μ (vertexHaar V k) H
    (fun x y a b => (h x y a b).trans (he x y b).symm)
  rw [gibbs, integral_tilted, pair_apply]
  erw [← hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [he, smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rfl

theorem sun_slab_reflection_positive {β : ℝ} (hb : 0 ≤ β) (F : X → ℂ) (hF : Continuous F) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫ p, star (F (reflect p).1.1) * F p.1.1 ∂gibbs s d U W μ β) = (r : ℂ) := by
  refine complex_cut_of_real (gibbs s d U W μ β) (fun p => p.1.1)
    (fun p => (reflect p).1.1) continuous_fst.fst continuous_fst.snd ?_ ?_ F hF
  · intro f g
    have hs : Symm (crossing s d U β) := by
      intro x y
      simp only [crossing, exp_apply, gram_apply]
      simp_rw [mul_comm (coord _ _ _ _ x)]
    rw [pairing, pairing, pair_step, pair_step, ← step_symm _ hs, real_inner_comm]
  · intro f
    rw [pairing]
    exact mul_nonneg (inv_nonneg.mpr (integral_nonneg (fun _ => (Real.exp_pos _).le)))
      (pair_exp_nonneg _ _ (div_nonneg hb (by positivity)) _)

namespace Cube

/-! A unit cube with open boundary. The four spatial vertices are numbered
counterclockwise starting at the lower left. Positive edges run right or up.
The two spatial Wilson squares couple the four crossing faces. -/

def src : Fin 4 → Fin 4 := ![0,1,3,0]
def dst : Fin 4 → Fin 4 := ![1,2,2,3]

abbrev SliceLinks (k : ℕ) := WilsonSquare (Color k)

def spatial (k : ℕ) (i : Fin 4) : C(SliceLinks k, Color k) :=
  ⟨fun x => x i, continuous_apply i⟩

def faceLog (k : ℕ) [NeZero k] (β : ℝ) : C(SliceLinks k, ℝ) :=
  ⟨fun x => β * traceProbe k (WilsonSquare.holonomy x),
    continuous_const.mul ((traceProbe_continuous k).comp (by
      unfold WilsonSquare.holonomy
      fun_prop))⟩

/-- All twelve links are integrated. There are two spatial and four
temporal plaquettes, all with the same Wilson coefficient. -/
abbrev cubeGibbs (k : ℕ) [NeZero k] (β : ℝ) :=
  gibbs src dst (spatial k) (faceLog k β) (vertexHaar (Fin 4) k) β

theorem six_faces (β : ℝ) (p : Config (SliceLinks k) (Fin 4) k) :
    logWeight src dst (spatial k) (faceLog k β) β p = β *
      (traceProbe k (WilsonSquare.holonomy p.1.1) +
       traceProbe k (WilsonSquare.holonomy p.1.2) +
       ∑ i : Fin 4, traceProbe k
         (p.1.1 i * p.2 (dst i) * (p.1.2 i)⁻¹ * (p.2 (src i))⁻¹)) := by
  simp only [logWeight, faceLog, ContinuousMap.coe_mk, square, spatial, mul_add]

theorem sun_cube_reflection_positive {β : ℝ} (hb : 0 ≤ β)
    (F : SliceLinks k → ℂ) (hF : Continuous F) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫ p, star (F (reflect p).1.1) * F p.1.1 ∂cubeGibbs k β) = (r : ℂ) :=
  sun_slab_reflection_positive src dst (spatial k) (faceLog k β)
    (vertexHaar (Fin 4) k) hb F hF

end Cube
end YangMills.OS.WilsonSlab
