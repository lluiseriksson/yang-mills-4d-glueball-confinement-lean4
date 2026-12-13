import Mathlib

/-! # Integration of continuous tests on compact probability spaces -/

noncomputable section
namespace YangMills.OS
open MeasureTheory
open scoped RealInnerProductSpace

namespace Slice
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

abbrev inc := (ContinuousMap.toLp 2 μ ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 2 μ)

theorem inner_inc (f g : C(X, ℝ)) :
    ⟪inc μ f, inc μ g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with x hx hy
  rw [hx, hy]
  exact mul_comm (g x) (f x)

theorem test_integrable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Slice

open Slice

theorem continuous_average {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → Y → ℝ}
    (hf : Continuous (fun z : X × Y => f z.1 z.2)) :
    Continuous (fun x => ∫ y, f x y ∂ν) := by
  let F : C(X × Y, ℝ) := ⟨_,hf⟩
  have h : Continuous (fun x => ⟪inc ν 1, inc ν (F.curry x)⟫) := (continuous_const (y := inc ν 1) (X := X)).inner
    ((inc ν).continuous.comp F.curry.continuous)
  simp only [inner_inc, ContinuousMap.one_apply, one_mul] at h
  exact h

section
variable {X Y : Type}
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

theorem swap_average (f : X → Y → ℝ) (hf : Continuous (fun p : X × Y => f p.1 p.2)) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  integral_integral_swap (test_integrable hf)

theorem split_average (f : X → Y → ℝ) (hf : Continuous (fun p : X × Y => f p.1 p.2)) :
    (∫ z, f z.1 z.2 ∂μ.prod ν) = ∫ x, ∫ y, f x y ∂ν ∂μ :=
  integral_prod _ (test_integrable hf)

end

end YangMills.OS
