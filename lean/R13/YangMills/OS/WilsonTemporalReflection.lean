import YangMills.OS.WilsonConfinement
import YangMills.OS.HankelTransfer

/-!
# Temporal reflection with the endpoint colors retained

At separation n the reflected form on translates i,j has entries
w(R,i+j+n). Even shifts include site reflection and odd shifts include
link reflection. The finite-graph argument keeps the open line until
after applying positivity of the transfer power.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonCylinder Filter Topology
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} (hb : 0 ≤ β)

/-- Move the left time evolution across the reflected pairing. -/
theorem openStep_pair (v : C(G.Links k,ℝ)) (i j n : ℕ) :
    ⟪inc (G.μ k) ((G.openStep k hb ^ i) v),
      inc (G.μ k) ((G.openStep k hb ^ n) ((G.openStep k hb ^ j) v))⟫ =
    ⟪inc (G.μ k) v,inc (G.μ k) ((G.openStep k hb ^ (i+j+n)) v)⟫ := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero,Module.End.one_apply,zero_add,Nat.add_comm j n,pow_add,Module.End.mul_apply]
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,step_symm _ (G.ground k hb).symmetric,
      show i+1+j+n = i+j+(n+1) by omega,← ih (n+1),pow_succ' _ n,Module.End.mul_apply]

theorem openMoment_reflection (f : C(G.Links k,ℝ)) (n : ℕ) :
    HankelPositive (fun t => G.openMoment hb f (t+n)) := by
  intro x
  let v := (G.ground k hb).ψ.val * f
  have h := G.openStep_pow_nonneg hb (∑ i ∈ x.support, x i • ((G.openStep k hb ^ i) v)) n
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    G.openStep_pair hb,← mul_assoc] at h
  simpa only [Finsupp.sum,openMoment,v,Nat.add_comm] using h

theorem openTrace_reflection (P : C(G.Links k,Color k)) (n : ℕ) :
    HankelPositive (fun t => G.openTrace hb P (t+n)) := by
  intro x
  have h := div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun a _ =>
    G.openMoment_reflection hb ((entry a).comp P) n x) (Nat.cast_nonneg (α := ℝ) k)
  simp only [Finsupp.sum,openTrace,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  unfold Finsupp.sum at h
  rw [Finset.sum_comm (s := Finset.univ)] at h
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := x.support)] at h
  exact h

namespace Thermo
open TwoSided
variable {μ : ProbabilityMeasure (Config k)} {hβ : 0 < β} {φ : ℕ → ℕ}

/-- Only finitely many path limits are used for each reflected test. -/
theorem Limit.staticLoop_reflection (L : Limit hβ φ μ) (R n : ℕ) :
    HankelPositive (fun t => (staticLoop μ R (t+n)).re) := by
  intro x
  unfold Finsupp.sum
  refine ge_of_tendsto (tendsto_finset_sum _ fun i _ =>
    tendsto_finset_sum _ fun j _ => (L.staticLoop_moment R (i+j+n)).const_mul (x i * x j)) ?_
  exact Eventually.of_forall fun _ => openTrace_reflection _ _ _ n x

theorem DLR.staticLoop_reflection (h : DLR β μ) (hk : 2 ≤ k) (hβ : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) (R n : ℕ) :
    HankelPositive (fun t => (staticLoop μ R (t+n)).re) := by
  obtain ⟨ν,L,_,hu,_⟩ := sun_3d_dlr hk hβ hw (k := k)
  rw [(hu μ).mp h]
  exact L.staticLoop_reflection R n

end Thermo
end YangMills.OS.SpatialGraph
