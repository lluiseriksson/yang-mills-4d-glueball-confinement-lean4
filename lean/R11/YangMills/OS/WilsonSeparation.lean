import YangMills.OS.WilsonBoundaryDecay

/-! # Separation of translated supports -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Finset
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} {S T : Finset Point}

def shifted (z : Point) (G : C(Config k,ℝ)) : C(Config k,ℝ) :=
  ⟨fun w => G (spacetimeShift z w),by fun_prop⟩

theorem shifted_norm [NeZero k] (z : Point) (G : C(Config k,ℝ)) : ‖shifted z G‖ ≤ ‖G‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun w => G.norm_coe_le_norm (spacetimeShift z w)

theorem OnSites.shifted {G : C(Config k,ℝ)} (ht : OnSites T G) (z : Point) :
    OnSites (T.image (· + z)) (Thermo.shifted z G) := by
  intro w v h
  exact ht _ _ fun x hx => h _ (mem_image_of_mem (· + z) hx)

theorem outer_depth (z : Point) (T : Finset Point) (x : Point) (hx : x ∈ T.image (· + z)) :
    depth (length₁ z - radius T) x = 0 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have h := length₁_add (-y) (y+z)
  rw [neg_add_cancel_left,length₁_neg] at h
  have := le_radius hy
  unfold depth
  omega

end YangMills.OS.SpatialGraph.Thermo
