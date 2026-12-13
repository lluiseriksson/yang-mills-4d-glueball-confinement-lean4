import YangMills.ClayCore.SchurPhysicalBridge
import YangMills.OS.WilsonAverages

/-!
# Kinematics of the Wilson link field

Shared coordinates, normalized trace and integration conventions for
both the periodic transfer construction and finite-region DLR equations.
-/

noncomputable section
namespace YangMills.OS
open MeasureTheory Filter Topology

abbrev Lattice (d : ℕ) := Fin d → ℤ

abbrev Color (k : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin k) ℂ)

variable {k : ℕ} [NeZero k]

def traceProbe (k : ℕ) [NeZero k] (g : Color k) : ℝ := fundamentalObservable k g / k

@[fun_prop] theorem traceProbe_continuous (k : ℕ) [NeZero k] : Continuous (traceProbe k) :=
  (Complex.continuous_re.comp (continuous_trace_sub k)).div_const _

theorem traceProbe_bound (g : Color k) : |traceProbe k g| ≤ 1 := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  rw [traceProbe, abs_div, abs_of_pos hk, div_le_iff₀ hk, one_mul]
  exact fundamentalObservable_bounded k g

namespace WilsonCylinder

scoped instance colorCountable (k : ℕ) : SecondCountableTopology (Color k) := by
  letI : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) := by
    change SecondCountableTopology (Fin k → Fin k → ℂ)
    infer_instance
  exact TopologicalSpace.secondCountableTopology_induced (Color k)
    (Matrix (Fin k) (Fin k) ℂ) (fun U => U.1)

scoped instance colorRight (k : ℕ) [NeZero k] :
    Measure.IsMulRightInvariant (sunHaarProb k) where
  map_mul_right_eq_self g := by
    letI : Measure.IsHaarMeasure (sunHaarProb k) := by unfold sunHaarProb; infer_instance
    let ν := (sunHaarProb k).map (· * g)
    haveI : IsProbabilityMeasure ν := by
      constructor
      unfold ν
      rw [Measure.map_apply (continuous_mul_const g).measurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have e := Measure.isMulInvariant_eq_smul_of_compactSpace ν (sunHaarProb k)
    have h : ν.haarScalarFactor (sunHaarProb k) = 1 := by
      have h₁ := (congrArg (fun m : Measure (Color k) => m Set.univ) e).symm
      change (ν.haarScalarFactor (sunHaarProb k) • (sunHaarProb k)) Set.univ = ν Set.univ at h₁
      rw [Measure.smul_apply,measure_univ,measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one] at h₁
      exact ENNReal.coe_injective h₁
    rw [h] at e
    exact e.trans (one_smul _ _)

end WilsonCylinder

namespace WilsonSlab

abbrev vertexHaar (V : Type) [Fintype V] (k : ℕ) [NeZero k] :
    Measure (V → Color k) := Measure.pi fun _ => sunHaarProb k

end WilsonSlab

namespace TwoSided

abbrev World (X A : Type) := (ℤ → X) × (ℤ → A)

section
variable {X A : Type}

def move (n : ℤ) (w : World X A) : World X A :=
  (fun t => w.1 (t+n),fun t => w.2 (t+n))

variable [TopologicalSpace X] [TopologicalSpace A]

@[fun_prop] theorem continuous_move (n : ℤ) : Continuous (move (X := X) (A := A) n) := by
  unfold move
  fun_prop

end

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X]

def expect (μ : ProbabilityMeasure X) (F : X → ℝ) : ℝ := ∫ x, F x ∂(μ : Measure X)

theorem weak_expect {μ : ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure X}
    (h : Tendsto ν atTop (𝓝 μ)) {F : X → ℝ} (hf : Continuous F) :
    Tendsto (fun m => expect (ν m) F) atTop (𝓝 (expect μ F)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfCompact ⟨F,hf⟩)

end TwoSided

namespace SpatialGraph.Thermo
open TwoSided

abbrev Space (k : ℕ) := Lattice 3 × Fin 3 → Color k
abbrev TimeLinks (k : ℕ) := Lattice 3 → Color k
abbrev Config (k : ℕ) := World (Space k) (TimeLinks k)

def translate (a : Lattice 3) (w : Config k) : Config k :=
  (fun t e => w.1 t (e.1 + a,e.2),fun t x => w.2 t (x+a))

omit [NeZero k] in
@[fun_prop] theorem continuous_translate (a : Lattice 3) :
    Continuous (translate (k := k) a) := by
  unfold translate
  fun_prop

end SpatialGraph.Thermo
end YangMills.OS
