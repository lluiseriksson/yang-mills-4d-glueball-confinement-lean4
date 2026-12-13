import YangMills.OS.WilsonSiteAction
import YangMills.OS.WilsonCutLocal

/-! # Exact localization of the two adjacent layer actions on the torus -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided Finset Filter
open scoped WilsonCylinder Fin.CommRing
set_option synthInstance.maxSize 4096

variable {N k : ℕ} [NeZero N] [NeZero k]

def torusRead (w : (torus 3 N).Paths k) (t : ℤ) (x : FinBox 3 N) : Block k :=
  (fun i => w.1 t ⟨⟨x,i,true⟩,rfl⟩, w.2 t x)

def torusAction (w : (torus 3 N).Paths k) (t : ℤ) (x : FinBox 3 N) :=
  bundle (torusRead w t x) (fun i => torusRead w t (x.shift i)) (torusRead w (t+1) x).1

theorem action_periodic (w : (torus 3 N).Paths k) (x : Lattice 3) (t : ℤ) :
    action (x,t) (periodic w) = torusAction w t (reduceSite N x) := by
  have he (v : Lattice 3) (s : ℤ) :
      read (periodic w) (v,s) = torusRead w s (reduceSite N v) := rfl
  simp only [action,up,Prod.mk_add_mk,add_zero,he,unitDir,reduce_shift,torusAction]

theorem sum_torusAction (w : (torus 3 N).Paths k) (t : ℤ) :
    (∑ x, torusAction w t x) = (torus 3 N).potential k (w.1 t) +
      ∑ e, traceProbe k (WilsonSlab.square (torus 3 N).src (torus 3 N).dst
        ((torus 3 N).spatial k) ((w.1 t, w.1 (t+1)), w.2 t) e) := by
  let faces : FinBox 3 N × Plane ≃ (torus 3 N).F :=
    ⟨fun p => ⟨p.1,p.2.val.1,p.2.val.2,p.2.property⟩,
      fun p => ⟨p.site,⟨(p.dir1,p.dir2),p.hlt⟩⟩,fun _ => rfl,fun _ => rfl⟩
  let edges : FinBox 3 N × Fin 3 ≃ (torus 3 N).E :=
    ⟨fun p => ⟨⟨p.1,p.2,true⟩,rfl⟩,fun e => (e.val.source,e.val.dir),fun _ => rfl,
      by rintro ⟨⟨x,i,b⟩,h⟩; cases h; rfl⟩
  unfold torusAction bundle spatialPart timePart
  rw [sum_add_distrib,potential_apply,← Equiv.sum_comp faces,← Equiv.sum_comp edges,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

theorem adjacent_eq (β : ℝ) (w : (torus 3 N).Paths k) :
    (torus 3 N).adjacent β w =
    β * ((∑ x, torusAction w 0 x) + ∑ x, torusAction w (-1) x) +
      β/2 * ((torus 3 N).potential k (w.1 1) - (torus 3 N).potential k (w.1 (-1))) := by
  rw [sum_torusAction,sum_torusAction]
  simp only [adjacent,layerLog,WilsonSlab.logWeight,faceLog,ContinuousMap.smul_apply,smul_eq_mul,
    zero_add,neg_add_cancel]
  ring

def originLinks (N : ℕ) [NeZero N] (b : Block k) : (torus 3 N).Links k :=
  fun e => if e.val.source = 0 then b.1 e.val.dir else 1

def originFrame (N : ℕ) [NeZero N] (b : Block k) : (torus 3 N).Frame k :=
  fun (v : FinBox 3 N) => if v = 0 then b.2 else 1

def originMove (N : ℕ) [NeZero N] (b : Block k) :=
  (torus 3 N).middle (originLinks N b) (originFrame N b)

omit [NeZero k] in
theorem torusRead_move (b : Block k) (w : (torus 3 N).Paths k) (t : ℤ) (x : FinBox 3 N) :
    torusRead (originMove N b * w) t x =
      (if t = 0 ∧ x = 0 then b else 1) * torusRead w t x := by
  apply Prod.ext
  · funext i
    by_cases ht : t = 0 <;> by_cases hx : x = 0 <;>
      simp [torusRead,originMove,middle,originLinks,ht,hx] <;> rfl
  · by_cases ht : t = 0 <;> by_cases hx : x = 0 <;>
      simp [torusRead,originMove,middle,originFrame,ht,hx] <;> rfl

def centers (N : ℕ) [NeZero N] := spatialSteps.image fun d => reduceSite N (-d)

theorem unchanged_now (b : Block k) (w : (torus 3 N).Paths k)
    (x : FinBox 3 N) (hx : x ∉ centers N) :
    torusAction (originMove N b * w) 0 x = torusAction w 0 x := by
  have hn : x ≠ 0 := by
    rintro rfl
    exact hx (mem_image.mpr ⟨0,mem_insert_self _ _,by ext; simp [reduceSite]⟩)
  have he (i : Fin 3) : x.shift i ≠ 0 := by
    intro hi
    apply hx
    refine mem_image.mpr ⟨unitDir i,mem_insert_of_mem (mem_image_of_mem unitDir (mem_univ i)),?_⟩
    apply (FinBox.shift_bijective i).injective
    change (reduceSite N (-unitDir i)).shift i = x.shift i
    rw [← reduce_shift,hi]
    ext; simp [unitDir,reduceSite]
  simp [torusAction,torusRead_move,hn,he]

theorem unchanged_prev (b : Block k) (w : (torus 3 N).Paths k)
    (x : FinBox 3 N) (hx : x ≠ 0) :
    torusAction (originMove N b * w) (-1) x = torusAction w (-1) x := by
  simp [torusAction,torusRead_move,hx]

theorem roots_zero (w : (torus 3 N).Paths k)
    (hi : Set.InjOn (fun d => reduceSite N (-d)) spatialSteps) :
    energy (roots 0) (periodic w) =
      torusAction w (-1) 0 + ∑ x ∈ centers N, torusAction w 0 x := by
  have h : up ∉ spatialSteps.image (fun d => (d,(0 : ℤ))) := by simp [up]
  have hi' : Function.Injective (fun d : Lattice 3 => (d,(0 : ℤ))) := fun _ _ e =>
    congrArg Prod.fst e
  have hn : Function.Injective (fun d : Point => 0-d) := fun _ _ e => sub_right_inj.mp e
  unfold energy roots steps centers
  rw [sum_image hn.injOn,sum_insert h,sum_image hi'.injOn,sum_image hi]
  have hz : reduceSite N 0 = 0 := by ext; simp [reduceSite]
  simp only [zero_sub,up,Prod.neg_mk,neg_zero,action_periodic,hz]

theorem adjacent_change (β : ℝ) (b : Block k) (w : (torus 3 N).Paths k)
    (hi : Set.InjOn (fun d => reduceSite N (-d)) spatialSteps) :
    let v := originMove N b * w
    (torus 3 N).adjacent β v - β * energy (roots 0) (periodic v) =
    (torus 3 N).adjacent β w - β * energy (roots 0) (periodic w) := by
  let v := originMove N b * w
  have ha : (∑ x ∈ centers N, torusAction v 0 x) - (∑ x ∈ centers N, torusAction w 0 x) =
      (∑ x, torusAction v 0 x) - (∑ x, torusAction w 0 x) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_subset (subset_univ _) fun x _ hx => sub_eq_zero.mpr (unchanged_now b w x hx)
  have hp : (∑ x, torusAction v (-1) x) - (∑ x, torusAction w (-1) x) =
      torusAction v (-1) 0 - torusAction w (-1) 0 := by
    rw [← sum_sub_distrib,sum_eq_single 0]
    · exact fun x _ hx => sub_eq_zero.mpr (unchanged_prev b w x hx)
    · simp
  have hv (t : ℤ) (ht : t ≠ 0) : v.1 t = w.1 t := by simp [v,originMove,middle,ht]
  dsimp only
  rw [adjacent_eq,adjacent_eq,roots_zero _ hi,roots_zero _ hi,hv 1 (by decide),hv (-1) (by decide)]
  linear_combination β * hp - β * ha

end YangMills.OS.SpatialGraph.Thermo
