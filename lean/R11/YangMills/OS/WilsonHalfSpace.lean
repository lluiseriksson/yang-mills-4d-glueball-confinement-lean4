import YangMills.OS.WilsonFrameAverage
import YangMills.OS.WilsonWindows

/-!
# Reflection and the sharp connected estimate for general half-path tests

At zero separation a boundary value need not be gauge invariant. At every
positive separation the matrix element uses its gauge projection on both
sides. The squared norm lost under projection only improves the bound.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory Slice TwoSided Filter Topology
open scoped WilsonCylinder RealInnerProductSpace
set_option synthInstance.maxSize 4096

namespace TwoSided
variable {X A : Type}

/-- Translation by n whole time steps into the future. -/
def delay (n : ℕ) (u : Half X A) := next^[n] u

theorem delay_succ (n : ℕ) (u : Half X A) : delay (n+1) u = delay n (next u) :=
  Function.iterate_succ_apply _ _ _

variable [TopologicalSpace X] [TopologicalSpace A]

@[fun_prop] theorem continuous_delay (n : ℕ) : Continuous (delay (X := X) (A := A) n) :=
  continuous_next.iterate n

end TwoSided

namespace SpatialGraph
variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} (hb : 0 ≤ β)

def amp (m : ℕ) (f : C(G.Rays k, ℝ)) : C(G.Links k, ℝ) :=
  ⟨fun x => G.rayIntegral hb m x (fun u => f (x,u)), by
    apply continuous_average _ (f := fun x u => G.weight hb m (x,u) * f (x,pad u))
    fun_prop⟩

theorem amp_step (m : ℕ) (f : C(G.Rays k, ℝ)) :
    G.amp hb (m+1) ⟨fun u => f (next u), by fun_prop⟩ =
      (G.cross hb (G.amp hb m f)).val := by
  ext x
  rw [G.cross_apply]
  exact G.ray_succ hb m x (fun u => f (next (x,u))) (by fun_prop)

theorem amp_pair (m n : ℕ) (f g : C(G.Rays k, ℝ)) :
    G.cut hb m n (fun w => f (past w) * g (future w)) =
      ∫ x, G.amp hb m f x * G.amp hb n g x ∂G.μ k := by
  have he (x : G.Links k) (u : G.Layers k m) (v : G.Layers k n) :
      G.weight hb m (x,u) * G.weight hb n (x,v) * (f (x,pad u) * g (x,pad v)) =
      G.weight hb m (x,u) * f (x,pad u) * (G.weight hb n (x,v) * g (x,pad v)) :=
    mul_mul_mul_comm _ _ _ _
  simp only [cut,past_glue,future_glue,amp,ContinuousMap.coe_mk,rayIntegral,he,
    integral_const_mul,integral_mul_const]

def rayVector (m : ℕ) (f : C(G.Rays k, ℝ)) : G.Hilbert k :=
  G.vector k (G.average (G.amp hb m f))

theorem amp_mean (m : ℕ) (f : C(G.Rays k, ℝ)) :
    G.cut hb m m (fun w => f (future w)) = ⟪G.vacuum k hb,G.rayVector hb m f⟫ := by
  have h := G.amp_pair hb m m 1 f
  simp only [ContinuousMap.one_apply,one_mul] at h
  have he (x : G.Links k) : G.amp hb m (1 : C(G.Rays k,ℝ)) x = (G.ground k hb).ψ.val x :=
    G.ray_one hb m x
  rw [h, real_inner_comm]
  change _ = ⟪G.vector k (G.average (G.amp hb m f)), G.vector k (G.ground k hb).ψ⟫
  rw [G.average_inner]
  simp_rw [he,mul_comm ((G.ground k hb).ψ.val _)]

theorem average_id (f : G.invariant k) : G.average f.val = f := by
  apply Subtype.ext
  ext x
  have h (a : G.Frame k) : f.val (G.gauge a x) = f.val x := f.property a x
  simp [average,h]

theorem amp_power (m n : ℕ) (g : C(G.Rays k, ℝ)) :
    ∃ b : G.invariant k, G.amp hb (m+(n+1)) ⟨fun u => g (delay (n+1) u), by fun_prop⟩ =
      b.val ∧ G.vector k b = (G.transfer k hb ^ (n+1)) (G.rayVector hb m g) := by
  let R := G.ground k hb
  induction n with
  | zero =>
    refine ⟨G.cross hb (G.amp hb m g),G.amp_step hb m g,?_⟩
    rw [pow_one]
    exact (R.transfer_state _).symm
  | succ n ih =>
    obtain ⟨b,he,hv⟩ := ih
    refine ⟨R.act b,?_,?_⟩
    · let f : C(G.Rays k, ℝ) := ⟨fun u => g (delay (n+1) u), by fun_prop⟩
      change G.amp hb (m+(n+1)+1) ⟨fun u => f (next u), by fun_prop⟩ = _
      rw [G.amp_step,show G.amp hb (m+(n+1)) f = b.val from he, cross, G.average_id]
    · rw [pow_succ',ContinuousLinearMap.mul_apply,← hv]
      exact (R.transfer_state b).symm

theorem amp_delayed (m n : ℕ) (f g : C(G.Rays k, ℝ)) :
    G.cut hb m (m+(n+1)) (fun w => f (past w) * g (delay (n+1) (future w))) =
      ⟪G.rayVector hb m f,(G.transfer k hb ^ (n+1)) (G.rayVector hb m g)⟫ := by
  obtain ⟨b,he,hv⟩ := G.amp_power hb m n g
  let d : C(G.Rays k, ℝ) := ⟨fun u => g (delay (n+1) u),by fun_prop⟩
  refine (G.amp_pair hb m (m+(n+1)) f d).trans ?_
  rw [show G.amp hb (m+(n+1)) d = b.val from he,← hv]
  exact (G.average_inner _ _).symm

end SpatialGraph
end YangMills.OS
