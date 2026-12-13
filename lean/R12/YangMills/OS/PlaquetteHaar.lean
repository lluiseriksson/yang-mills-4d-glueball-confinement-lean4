import YangMills.L1_GibbsMeasure.PolymerExpansion

/-! # Integrating out a single boundary edge at zero coupling

The first link of a plaquette is free under product Haar. Averaging its left
translation factors off a class function of the plaquette, even when the
other observable depends on the other three links.
-/

noncomputable section
namespace YangMills.OS

open MeasureTheory GaugeConfig

variable {d N : ℕ} [NeZero d] [NeZero N] {G : Type*} [Group G]

def firstLink (p : ConcretePlaquette d N) : PosEdge d N :=
  ⟨⟨p.site, p.dir1, true⟩, rfl⟩

/-- Left multiply the first link by g, leaving all other positive links unchanged. -/
def linkMultiplier (p : ConcretePlaquette d N) (g : G) (e : PosEdge d N) : G :=
  if e = firstLink p then g else 1

variable [MeasurableSpace G]

theorem link_holonomy (p : ConcretePlaquette d N) (g : G) (x : PosEdge d N → G)
    (q : ConcretePlaquette d N) (hdir : q.dir2 ≠ p.dir1)
    (hsite : q.site.shift q.dir2 ≠ p.site) :
    plaquetteHolonomy (gaugeConfigMEquiv (linkMultiplier p g * x)) q =
      linkMultiplier p g (firstLink q) * plaquetteHolonomy (gaugeConfigMEquiv x) q := by
  let e (s : FinBox d N) (i : Fin d) : PosEdge d N := ⟨⟨s, i, true⟩, rfl⟩
  have hol (y : PosEdge d N → G) :
      plaquetteHolonomy (gaugeConfigMEquiv y) q =
        y (firstLink q) * y (e (q.site.shift q.dir1) q.dir2) *
          (y (e (q.site.shift q.dir2) q.dir1))⁻¹ * (y (e q.site q.dir2))⁻¹ := by
    change posToFun y (q.edges 0) * posToFun y (q.edges 1) *
      posToFun y (q.edges 2) * posToFun y (q.edges 3) = _
    simp [posToFun, ConcretePlaquette.edges, firstLink, e]
  have h2 (s : FinBox d N) : linkMultiplier p g (e s q.dir2) = 1 :=
    if_neg fun h => hdir (congrArg (fun z : PosEdge d N => z.val.dir) h)
  have h3 : linkMultiplier p g (e (q.site.shift q.dir2) q.dir1) = 1 :=
    if_neg fun h => hsite (congrArg (fun z : PosEdge d N => z.val.source) h)
  simp only [hol, Pi.mul_apply, h2, h3, one_mul, mul_assoc]

variable [MeasurableMul₂ G] [MeasurableInv G]

/-- Factorization with a bounded observable unchanged by this link translation.
Cyclicity permits using only left invariance of the Haar probability. -/
theorem integral_plaquette_mul (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (p : ConcretePlaquette d N) (hp : p.site.shift p.dir2 ≠ p.site)
    {f : G → ℝ} (hm : Measurable f) (hf : ∀ g, |f g| ≤ 1) (hcyc : ∀ a b, f (a*b) = f (b*a))
    {W : GaugeConfig d N G → ℝ} (hw : Measurable W) (hb : ∀ A, |W A| ≤ 1)
    (hfix : ∀ (g : G) (x : PosEdge d N → G),
      W (gaugeConfigMEquiv (linkMultiplier p g * x)) = W (gaugeConfigMEquiv x)) :
    (∫ A, f (plaquetteHolonomy A p) * W A ∂(gaugeMeasureFrom μ)) =
      (∫ g, f g ∂μ) * ∫ A, W A ∂(gaugeMeasureFrom μ) := by
  let ν := gaugeMeasureFrom (d := d) (N := N) μ
  let F (g : G) (A : GaugeConfig d N G) := f (g * plaquetteHolonomy A p) * W A
  have inv (g : G) : (∫ A, F g A ∂ν) = ∫ A, f (plaquetteHolonomy A p) * W A ∂ν := by
    have eq : ν = Measure.map (gaugeConfigMEquiv (G := G))
        (Measure.pi fun _ : PosEdge d N => μ) := rfl
    rw [eq, integral_map_equiv, integral_map_equiv]
    let L (x : PosEdge d N → G) :=
      f (plaquetteHolonomy (gaugeConfigMEquiv x) p) * W (gaugeConfigMEquiv x)
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := Measure.pi fun _ : PosEdge d N => μ)
      L (linkMultiplier p g))
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [L, F]
    rw [hfix, link_holonomy p g x p (ne_of_lt p.hlt).symm hp]
    simp [linkMultiplier]
  have hmeas : Measurable (fun A : GaugeConfig d N G => plaquetteHolonomy A p) :=
    measurable_plaquetteHolonomy p
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    have h : Measurable (Function.uncurry F) :=
      (hm.comp (measurable_fst.mul (hmeas.comp measurable_snd))).mul (hw.comp measurable_snd)
    apply Integrable.of_bound h.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (abs_mul _ _).le.trans (mul_le_one₀ (hf _) (abs_nonneg _) (hb _))
  have hav (A : GaugeConfig d N G) : (∫ g, F g A ∂μ) = (∫ g, f g ∂μ) * W A := by
    unfold F
    simp_rw [hcyc _ (plaquetteHolonomy A p)]
    rw [integral_mul_const, integral_mul_left_eq_self]
  have h := integral_integral_swap (f := F) hF
  simp_rw [inv, hav] at h
  simpa only [integral_const, probReal_univ, one_smul, integral_const_mul] using h

end YangMills.OS
