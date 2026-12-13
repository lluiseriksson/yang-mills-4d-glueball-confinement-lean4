import YangMills.OS.WilsonTemporalConvexity
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Exact upper spectral edge of the rectangular-loop transfer

The Hilbert space is the Hankel completion of the time translates of
one open line at fixed separation. Its step has both a sharp norm and
a largest real spectral value. No discrete spectral decomposition is used.
-/

noncomputable section
namespace YangMills.OS
open Filter Topology MeasureTheory UniformSpace
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 4096

namespace Hankel

/-- Link reflection makes the **one** step on the completion positive. -/
theorem step_positive (D : Data) (h : HankelPositive (fun n => D.cov (n+1)))
    {S : Sector D →L[ℝ] Sector D} (hs : ∀ x y, ⟪S x,y⟫ = ⟪x,S y⟫)
    (ht : ∀ x : Test D, S x = (advance D 1 x : Sector D)) : S.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨hs,fun x => ?_⟩
  induction x using Completion.induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | ih x =>
    change 0 ≤ ⟪S (x : Sector D),(x : Sector D)⟫
    rw [ht,Completion.inner_coe]
    change 0 ≤ (Finsupp.mapDomain (· + 1) x).sum fun i a =>
      x.sum fun j b => a * b * D.cov (i+j)
    rw [Finsupp.sum_mapDomain_index_inj (f := fun i : ℕ => i+1) (fun _ _ e => Nat.add_right_cancel e)]
    simpa only [Nat.add_right_comm _ 1] using h x

/-- If the Rayleigh quotients approach the norm bound r, a bounded
inverse of rI - S would force 1 ≤ 0. -/
theorem edge_mem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : E →L[ℝ] E} {r : ℝ} (hb : ‖S‖ ≤ r)
    (v : ℕ → E) (hv : ∀ n, 0 < ‖v n‖ ^ 2)
    (ht : Tendsto (fun n => ⟪v n,S (v n)⟫ / ‖v n‖ ^ 2) atTop (𝓝 r)) :
    r ∈ spectrum ℝ S := by
  by_contra hn
  obtain ⟨B,hB⟩ := (spectrum.notMem_iff.mp hn).exists_left_inv
  have hr := (norm_nonneg _).trans hb
  have est (x : E) :
      ‖x‖^2 ≤ ‖B‖^2 * (2*r*(r*‖x‖^2 - ⟪x,S x⟫)) := by
    have e : B (r • x - S x) = x := by
      simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
        Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply] using DFunLike.congr_fun hB x
    have hi := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (r • x - S x)) 2
    rw [e,mul_pow] at hi
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hr,real_inner_smul_left]
    have hu := pow_le_pow_left₀ (norm_nonneg _) (S.le_of_opNorm_le hb x) 2
    linarith only [hu]
  have hlim := ((tendsto_const_nhds (x := r)).sub ht).const_mul (‖B‖^2 * (2*r))
  have hbad : 1 ≤ ‖B‖^2 * (2*r) * (r-r) := by
    apply ge_of_tendsto hlim
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [← mul_le_mul_iff_left₀ (hv n),one_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ (hv n).ne',
      mul_assoc]
    exact est _
  norm_num at hbad

/-- The diagonal matrix coefficients of the single-time vectors give
the even subsequence of the forward ratios. -/
theorem spectral_edge (D : Data) (hp : ∀ n, 0 < D.cov n)
    {r : ℝ} (hr : 0 < r) (hc : ∀ n, |D.cov n| ≤ r ^ n)
    (hl : HankelPositive (fun n => D.cov (n+1)))
    (ht : Tendsto (fun n => D.cov (n+1) / D.cov n) atTop (𝓝 r)) :
    ∃ S : Sector D →L[ℝ] Sector D, S.IsPositive ∧ ‖S‖ = r ∧
      IsGreatest (spectrum ℝ S) r ∧ spectrum ℝ S ⊆ Set.Icc 0 r ∧
      (∀ x : Test D, S x = (advance D 1 x : Sector D)) ∧
      ∀ n : ℕ, ⟪source D,(S ^ n) (source D)⟫ = D.cov n := by
  obtain ⟨S,hb,hs,hstep,hm⟩ := reconstruct D hr zero_le_one (by simpa only [one_mul] using hc)
  have hpos := step_positive D hl hs hstep
  let v (n : ℕ) : Sector D := ((Finsupp.single n 1 : Test D) : Sector D)
  have pair (i j : ℕ) : ⟪v i,v j⟫ = D.cov (i+j) := by
    unfold v
    rw [Completion.inner_coe (E := Test D),inner_single,one_mul,one_mul]
  have sqv (i : ℕ) : ‖v i‖ ^ 2 = D.cov (i+i) := by rw [← real_inner_self_eq_norm_sq,pair]
  have step (i : ℕ) : S (v i) = v (i+1) := by unfold v; rw [hstep,advance_single]
  have hmem : r ∈ spectrum ℝ S := by
    refine edge_mem hb v (fun n => (hp _).trans_eq (sqv n).symm) ?_
    have ht' : Tendsto (fun n : ℕ => n+n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
    simpa only [step,pair,sqv,← Nat.add_assoc,Function.comp_def] using ht.comp ht'
  have hu (a : ℝ) (ha : a ∈ spectrum ℝ S) := (le_abs_self a).trans (spectrum_bound hb a ha)
  exact ⟨S,hpos,le_antisymm hb ((le_abs_self r).trans (spectrum_bound le_rfl r hmem)),
    ⟨hmem,fun a ha => hu a ha⟩,
    fun a ha => ⟨SpectrumRestricts.nnreal_iff.mp hpos.spectrumRestricts a ha,hu a ha⟩,
    hstep,hm⟩

end Hankel

namespace SpatialGraph.Thermo
open TwoSided
open scoped WilsonCylinder
variable {k : ℕ} [NeZero k] {β : ℝ} {μ : ProbabilityMeasure (Config k)}

/-- The source has norm one even for zero separation. The spectrum here
is that of the sector reconstructed from one fixed width. -/
def LoopTransfer (μ : ProbabilityMeasure (Config k)) (R : ℕ) : Prop :=
  ∃ (D : Hankel.Data) (S : Hankel.Sector D →L[ℝ] Hankel.Sector D),
    D.cov = (fun T => (staticLoop μ R T).re) ∧ ‖Hankel.source D‖ = 1 ∧
    S.IsPositive ∧ ‖S‖ = Real.exp (-staticPotential μ R) ∧
    IsGreatest (spectrum ℝ S) (Real.exp (-staticPotential μ R)) ∧
    spectrum ℝ S ⊆ Set.Icc 0 (Real.exp (-staticPotential μ R)) ∧
    (∀ x : Hankel.Test D, S x = (Hankel.advance D 1 x : Hankel.Sector D)) ∧
    ∀ T : ℕ, ⟪Hankel.source D,(S ^ T) (Hankel.source D)⟫ = (staticLoop μ R T).re

theorem DLR.loopTransfer (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (R : ℕ) : LoopTransfer μ R := by
  let D : Hankel.Data := ⟨fun T => (staticLoop μ R T).re,h.staticLoop_reflection hk hb hw R 0⟩
  obtain ⟨S,hs,hn,he,hb',ht,hm⟩ := Hankel.spectral_edge D
    (h.staticLoop_pos hk hb hw R) (Real.exp_pos _) (h.staticLoop_spectral_bound hk hb hw R)
    (h.staticLoop_reflection hk hb hw R 1) (h.timeRatio_limit hk hb hw R)
  refine ⟨D,S,rfl,?_,hs,hn,he,hb',ht,hm⟩
  have h0 := hm 0
  rw [pow_zero,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq] at h0
  change _ = (staticLoop μ R 0).re at h0
  rw [staticLoop_zero,Complex.one_re] at h0
  nlinarith [norm_nonneg (Hankel.source D)]

end SpatialGraph.Thermo
end YangMills.OS
