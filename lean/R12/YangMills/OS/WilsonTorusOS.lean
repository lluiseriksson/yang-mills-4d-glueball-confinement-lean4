import YangMills.OS.OSSpatialMassGap
import YangMills.OS.WilsonGraphEnergy
import YangMills.OS.WilsonTorusPeriods

/-!
# Uniform strong-coupling OS reconstruction in 3+1 lattice dimensions

The normalized Wilson transfer on a periodic spatial N³ torus is the
one-step operator. At integer times the matrix elements are stationary
Wilson path integrals with Perron boundary factors. Fractional time is
defined by the positive functional calculus. All volumes are finite and
the lattice spacing is fixed. No infinite-volume or continuum limit is taken.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory
open scoped InnerProductSpace WilsonCylinder Fin.CommRing

theorem window_49 : window 49 = Real.log (393/392) / 4 := by
  norm_num [window]

namespace Torus

variable {N k : ℕ} [NeZero N] [NeZero k] {β : ℝ}
    (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) (hN : 2 ≤ N)

/-- Use the common upper bound 1/2 for the real fluctuation operator.
Strict positivity on the entire completion gives injectivity. -/
def realStep : RealStep ((torus 3 N).Hilbert k) (1/2) where
  T := (torus 3 N).transfer k hb.le
  Ω := (torus 3 N).vacuum k hb.le
  vac := ((torus 3 N).ground k hb.le).vacuum_transfer
  strict := (torus 3 N).strict_positive k hb
  bound := (sun_3d_uniform_gap hk hb (window_49.symm ▸ hw) N hN).1.bound
  rate_pos := by norm_num
  rate_lt := by norm_num

local notation "R" => realStep hk hb hw hN

def geometric : RealStep.Translations R 3 where
  U := V
  zero := V_zero
  add := V_add
  fixed := V_vacuum hb
  comm := V_transfer hb.le

/-- Spatial translations and continuous OS time built from the same
periodic spatial Wilson operator. -/
def spatialOS : SpatialOSData (RealStep.Tests R) 3 :=
  (geometric hk hb hw hN).spatial

local notation "S" => spatialOS hk hb hw hN
local notation "D" => SpatialOSData.toOSData S

def physical (v : (torus 3 N).Hilbert k) : OSHilbert (OSData.B D) := RealStep.embed R v

theorem physical_inner (v w : (torus 3 N).Hilbert k) :
    ⟪physical hk hb hw hN v,physical hk hb hw hN w⟫_ℂ = (⟪v,w⟫_ℝ : ℂ) :=
  RealStep.embed_inner R v w

theorem physical_total :
    Dense (Submodule.span ℂ (Set.range (physical hk hb hw hN)) : Set (OSHilbert (OSData.B D))) :=
  RealStep.embed_total R

theorem physical_vacuum :
    physical hk hb hw hN ((torus 3 N).vacuum k hb.le) = osVacuum D :=
  RealStep.embed_vac R

theorem physical_translation (a : Lattice 3) (v : (torus 3 N).Hilbert k) :
    (S).V a (physical hk hb hw hN v) = physical hk hb hw hN (V a v) :=
  (geometric hk hb hw hN).spatial_embed a v

theorem translation_kernel (a : Lattice 3) :
    (∀ v, (S).V a v = v) ↔ ∀ i, (a i : Fin N) = 0 :=
  ((geometric hk hb hw hN).kernel_iff a).trans (V_kernel hN hk a)

theorem physical_nat (n : ℕ) (v : (torus 3 N).Hilbert k) :
    osTransfer D n (physical hk hb hw hN v) =
      physical hk hb hw hN (((torus 3 N).transfer k hb.le ^ n) v) :=
  RealStep.transfer_nat R n v

/-- Every integer time, including zero, uses the original Wilson path
probability on spatial slices and shared temporal vertex links. -/
theorem gibbs (n : ℕ) (f g : (torus 3 N).invariant k) :
    ⟪physical hk hb hw hN ((torus 3 N).observable hb.le f),
      osTransfer D n (physical hk hb hw hN ((torus 3 N).observable hb.le g))⟫_ℂ =
    Complex.ofReal (∫ p, f.val p.1 * g.val ((torus 3 N).last n p) ∂(torus 3 N).pathGibbs k hb.le n) := by
  rw [(torus 3 N).sun_graph_gibbs_pair hb.le n f g]
  exact RealStep.matrix_element R n _ _

theorem clustering : OSExpClustering D (Real.log 2) := by
  have he : -Real.log (1/2) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  exact he ▸ RealStep.clustering R

theorem unbounded (C : ℝ) :
    ∃ v : osHamDomain D, C * ‖v.val‖^2 < (⟪v.val,osHam D v⟫_ℂ).re :=
  (torus 3 N).graph_unbounded ((torus 3 N).cycle_of_face (torus_face (by decide) hN))
    hk hb.le R rfl C

theorem massive : SpatialMassGap S (Real.log 2) :=
  (S).massive (clustering hk hb hw hN) (unbounded hk hb hw hN)

theorem hamiltonian_gap (v : osHamDomain D) (hv : ⟪osVacuum D,v.val⟫_ℂ = 0) :
    Real.log 2 * ‖v.val‖^2 ≤ (⟪v.val,osHamiltonian D v⟫_ℂ).re :=
  (massive hk hb hw hN).time.ham_gap v hv

end Torus

/-- Uniform in spatial side and color count. The time package includes the
full vacuum-complement form bound and the projected resolvent, as well as
real-time evolution with the same self-adjoint generator. -/
theorem sun_3d_spatial_os {k : ℕ} [NeZero k] {β : ℝ}
    (hk : 2 ≤ k) (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < Real.log 2 ∧ ∀ N : ℕ, ∀ [NeZero N], ∀ hN : 2 ≤ N,
      TransferGap ((torus 3 N).transfer k hb.le) ((torus 3 N).vacuum k hb.le) (1/2) ∧
      0 < ‖projectedTransfer ((torus 3 N).transfer k hb.le) ((torus 3 N).vacuum k hb.le)‖ ∧
      ¬ FiniteDimensional ℝ ((torus 3 N).Hilbert k) ∧
      (∀ a, (∀ v, (Torus.spatialOS hk hb hw hN).V a v = v) ↔ ∀ i, (a i : Fin N) = 0) ∧
      SpatialMassGap (Torus.spatialOS hk hb hw hN) (Real.log 2) := by
  refine ⟨Real.log_pos (by norm_num), fun N _ hN => ?_⟩
  have h := sun_3d_uniform_gap hk hb (window_49.symm ▸ hw) N hN
  exact ⟨h.1, h.2, (torus 3 N).real_infinite
    ((torus 3 N).cycle_of_face (torus_face (by decide) hN)) hk,
    Torus.translation_kernel hk hb hw hN, Torus.massive hk hb hw hN⟩

end YangMills.OS.SpatialGraph
