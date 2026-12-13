import YangMills.OS.WilsonRectangleMoments
import YangMills.OS.WilsonOSPair

/-!
# Connected spatial plaquettes and the coupling-dependent rate

Keep the finite graph cluster factor all the way to the limit. The
observable lives on a boundary slice and is already gauge invariant,
so the ordinary two-endpoint Gibbs formula applies.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096

theorem centered_power_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : H} {T : H →L[ℝ] H} (ht : VacuumTransfer T Ω)
    {r : ℝ} (hg : ‖projectedTransfer T Ω‖ ≤ r) (v : H) (n : ℕ) :
    connCorr T Ω v n ≤ connCorr T Ω v 0 * r ^ n := by
  let w := v - ⟪Ω,v⟫ • Ω
  have he (m : ℕ) : ⟪w,(T^m) w⟫ = connCorr T Ω v m := by
    unfold w connCorr
    rw [map_sub,map_smul,ht.pow_fix,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      ht.inner_vacuum_self,← ht.pow_symm m Ω v,ht.pow_fix,real_inner_comm Ω v]
    ring
  have ho : ⟪Ω,w⟫ = 0 := WilsonSlab.Cube.center_orthogonal ht v
  have h := le_of_abs_le (clustering_of_gap ht hg w n)
  rw [connCorr,ho,zero_pow (by decide : 2 ≠ 0),sub_zero,he,← real_inner_self_eq_norm_sq] at h
  simpa only [← he,pow_zero,ContinuousLinearMap.one_apply] using h

namespace Thermo
variable {k N : ℕ} [NeZero k] [NeZero N] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}

/-- Normalized real trace of the 0,1 spatial square based at the spatial origin. -/
def spatialPlaquette (n : ℕ) (w : Config k) := traceProbe k (square (w.1 n))

@[fun_prop] theorem continuous_spatialPlaquette (n : ℕ) :
    Continuous (spatialPlaquette (k := k) n) :=
  (traceProbe_continuous k).comp (square_cont.comp (by fun_prop))

def plaquetteCov (μ : ProbabilityMeasure (Config k)) := connected μ (probe k)

theorem plaquette_pair (μ : ProbabilityMeasure (Config k)) (n : ℕ) :
    reflected μ (probe k) (probe k) n =
      expect μ (fun w => spatialPlaquette 0 w * spatialPlaquette n w) := by
  simp only [reflected,← future_delay]
  simp only [probe,future,past,move,zero_add,ContinuousMap.coe_mk]
  rfl

theorem Limit.plaquette_covariance (L : Limit hb φ μ) (n : ℕ) :
    plaquetteCov μ n = expect μ (fun w => spatialPlaquette 0 w * spatialPlaquette n w) -
      expect μ (spatialPlaquette 0) * expect μ (spatialPlaquette n) := by
  have ht := L.translations 0 n (spatialPlaquette 0) (continuous_spatialPlaquette 0)
  simp only [spatialPlaquette,translate,move,Nat.cast_zero,zero_add,add_zero] at ht
  have he : expect μ (spatialPlaquette n) = expect μ (spatialPlaquette 0) := ht
  rw [plaquetteCov,connected,plaquette_pair,he,sq]
  rfl

theorem plaquetteCov_zero_le (μ : ProbabilityMeasure (Config k)) : plaquetteCov μ 0 ≤ 1 := by
  rw [plaquetteCov,connected,plaquette_pair]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  have hi : (∫ _ : Config k, (1 : ℝ) ∂(μ : Measure _)) = 1 := by simp
  refine le_trans ?_ hi.le
  refine integral_mono (Slice.test_integrable (by fun_prop)) (integrable_const _) fun w => ?_
  rw [← sq,← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (traceProbe_bound _)

def torusProbe (N k : ℕ) [NeZero N] [NeZero k] : (torus 3 N).invariant k :=
  let f : C(Color k,ℝ) := ⟨traceProbe k,traceProbe_continuous k⟩
  ⟨f.comp (torusSquare N k),loop_invariant (f := f) (by
    intro a g
    change traceProbe k (a*g*a⁻¹) = traceProbe k g
    rw [traceProbe_cyclic,inv_mul_cancel_left])⟩

theorem volume_plaquetteCov (hb : 0 < β) (n : ℕ) :
    let G := torus 3 N
    plaquetteCov (volume k hb.le N) n =
      connCorr (G.transfer k hb.le) (G.vacuum k hb.le) (G.observable hb.le (torusProbe N k)) n := by
  let G := torus 3 N
  let f := torusProbe N k
  have e (w : G.Paths k) : move 0 w = w := by simp [move]
  have h0 (p : G.History k n) : spatialPlaquette 0 (periodic (G.forward n p)) = f.val p.1 := rfl
  have hn (p : G.History k n) :
      spatialPlaquette n (periodic (G.forward n p)) = f.val (G.last n p) := by
    simp only [spatialPlaquette,periodic,forward_last]
    rfl
  have cropn (w : Config k) : spatialPlaquette n (crop 0 n w) = spatialPlaquette n w := by
    have same : (crop 0 n w).1 n = w.1 n := by
      cases n with
      | zero => rfl
      | succ m =>
        change (pad _ m).2 = _
        rw [pad,dif_pos (by omega)]
        rfl
    rw [spatialPlaquette,spatialPlaquette,same]
  have hp := volume_window (N := N) hb.le 0 n (fun w : Config k =>
    spatialPlaquette 0 w * spatialPlaquette n w) (by fun_prop) (fun w => by dsimp only; rw [cropn]; rfl)
  have hm := volume_window (N := N) hb.le 0 n (spatialPlaquette (k := k) 0)
    (continuous_spatialPlaquette 0) (fun _ => rfl)
  simp only [Nat.add_zero,Nat.cast_zero,e] at hp hm
  dsimp only [G] at h0 hn
  simp only [h0,hn] at hp hm
  rw [G.sun_graph_gibbs_pair hb.le n f f] at hp
  rw [(G.graph_marginals hb.le n f).1] at hm
  dsimp only
  rw [plaquetteCov,connected,plaquette_pair,connCorr]
  exact congrArg₂ (fun x y : ℝ => x - y^2) hp hm

theorem clusterRate_window (hw : β ≤ Real.log (393/392) / 4) : clusterRate 49 β ≤ 1/2 :=
  clusterRate_le_half (by decide) (window_49.symm ▸ hw)

theorem Limit.plaquette_decay (L : Limit hb φ μ) (hw : β ≤ Real.log (393/392) / 4) (n : ℕ) :
    plaquetteCov μ n ≤ plaquetteCov μ 0 * clusterRate 49 β ^ n := by
  have ht (t : ℕ) : Tendsto (fun i => plaquetteCov (volume k hb.le (φ i+2)) t)
      atTop (𝓝 (plaquetteCov μ t)) :=
    (L.pair (probe k) (probe k) t).sub
      ((L.correlation (fun w => probe k (future w)) (by fun_prop)).pow 2)
  apply le_of_tendsto_of_tendsto (ht n) ((ht 0).mul_const _)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [volume_plaquetteCov hb,volume_plaquetteCov hb]
  let G := torus 3 (φ i+2)
  letI : DecidableEq G.E := Thermo.dec _
  have gap := G.sun_graph_strong_gap (L := 49) (torus_load 3 _) (by decide) hb
    ((clusterRate_window hw).trans_lt (by norm_num)) k
  exact centered_power_bound gap.vacuum gap.bound _ _

end Thermo
end YangMills.OS.SpatialGraph
