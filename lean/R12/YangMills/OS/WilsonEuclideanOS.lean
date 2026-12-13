import YangMills.OS.WilsonFrames
import YangMills.OS.WilsonOSCluster
import YangMills.OS.WilsonOSPlaquette

/-!
# The hypercubic Wilson state and its joint OS mass gap

One DLR probability, its full periodic limit and one physical completion
work in every translated, signed and permuted coordinate frame. Time
in the OS semigroup is continuous and nonnegative. The field itself
lives at fixed lattice spacing throughout.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory TwoSided Filter Topology
open scoped WilsonCylinder InnerProductSpace
set_option synthInstance.maxSize 4096

namespace Thermo

variable {k : ℕ} [NeZero k] {β : ℝ} {hb : 0 < β}
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Config k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem DLR.hypercubic (h : DLR β μ) (hk : 2 ≤ k) (hb : 0 < β)
    (hw : β ≤ Real.log (393/392) / 4) : Hypercubic μ := by
  obtain ⟨ν,L,_,hu,_⟩ := sun_3d_dlr hk hb hw (k := k)
  rw [(hu μ).mp h]
  exact L.hypercubic hw

namespace LatticeFrame
variable (b : LatticeFrame)

theorem pairing_reflected (h : Hypercubic μ) (f g : Test k) (n : ℕ) :
    b.pairing μ f g 0 n = reflected μ f g n := by
  rw [b.pairing_eq h,reflected]
  have e : shiftTest 0 g = g := ContinuousMap.ext fun u => by simp [shiftTest]
  simp_rw [← shift_delay,e]

def connectedPair (μ : ProbabilityMeasure (Config k)) (f : Test k) (n : ℕ) :=
  b.pairing μ f f 0 n - expect μ (fun w => f (future (b.field w))) ^ 2

theorem connectedPair_eq (h : Hypercubic μ) (f : Test k) (n : ℕ) :
    b.connectedPair μ f n = connected μ f n := by
  rw [connectedPair,b.pairing_reflected h,b.expect_field h
    (F := fun w => f (future w)) (by fun_prop)]
  rfl

end LatticeFrame

variable (A : Reconstruction μ H) (L : Limit hb φ μ)

local notation "S" => A.system L
local notation "D" => SpatialOSData.toOSData (A.system L)
local notation "K" => OSHilbert (OSData.B D)
local notation "Ω" => osVacuum D

theorem Reconstruction.frame_pair (hw : β ≤ Real.log (393/392) / 4)
    (b : LatticeFrame) (f g : physical k) (a : Lattice 3) (n : ℕ) :
    ⟪A.J L f,(S).euclidean (a,n) (A.J L g)⟫_ℂ = (b.pairing μ f.val g.val a n : ℂ) := by
  rw [b.pairing_eq (L.hypercubic hw)]
  exact A.joint_pair L f g a n

theorem Reconstruction.frame_link_pair (hw : β ≤ Real.log (393/392) / 4)
    (b : LatticeFrame) (f g : Test k) (a : Lattice 3) (n : ℕ) :
    ⟪A.link L f,(S).euclidean (a,n) (A.link L g)⟫_ℂ = (b.pairing μ f g a (n+1) : ℂ) := by
  change ⟪_,(S).V a (osTransfer D n (A.link L g))⟫_ℂ = _
  rw [← (S).transfer,A.link_shift,A.link_pair,b.pairing_eq (L.hypercubic hw),reflected]
  simp_rw [shift_delay]

/-- Every gap and clustering statement uses the reconstruction of this
very law. The frame parameter transforms both the cut and displacement. -/
structure EuclideanOS : Prop where
  infinite : InfiniteOS A L
  symmetry : Hypercubic μ
  words : ∀ b : LatticeFrame, ∀ ls,
    meanℂ μ (wilsonWord k (ls.map b.letter)) = meanℂ μ (wilsonWord k ls)
  reflection : ∀ b : LatticeFrame, ∀ (f : Test k) (n : ℕ), 0 ≤ b.pairing μ f f 0 n
  plaquette : ∀ b : LatticeFrame, ∀ n : ℕ, 0 < b.connectedPair μ (probe k) n ∧
    b.connectedPair μ (probe k) n ≤ b.connectedPair μ (probe k) 0 * (1/2)^n
  site : ∀ b : LatticeFrame, ∀ (f g : physical k) (a : Lattice 3) (n : ℕ),
    ⟪A.J L f,(S).euclidean (a,n) (A.J L g)⟫_ℂ = (b.pairing μ f.val g.val a n : ℂ)
  link : ∀ b : LatticeFrame, ∀ (f g : Test k) (a : Lattice 3) (n : ℕ),
    ⟪A.link L f,(S).euclidean (a,n) (A.link L g)⟫_ℂ = (b.pairing μ f g a (n+1) : ℂ)
  spectrum : (S).JointSpectrum 0 0 ∧
    ∀ {χ E}, (S).JointSpectrum χ E → (χ = 0 ∧ E = 0) ∨ Real.log 2 ≤ E
  contraction : ∀ (a : Lattice 3) (t : NNReal) (v : K), ⟪Ω,v⟫_ℂ = 0 →
    ‖(S).euclidean (a,t) v‖ ≤ Real.exp (-(Real.log 2) * (t : ℝ)) * ‖v‖
  cluster : JointClustering (S)
  spatial_eigen : ∀ {a : Lattice 3}, a ≠ 0 → ∀ {v : K} {c : ℂ},
    (S).V a v = c • v → v = ⟪Ω,v⟫_ℂ • Ω
  excitation : A.excitation L ≠ 0 ∧ ⟪Ω,A.excitation L⟫_ℂ = 0 ∧
    (∀ n : ℕ, ⟪A.excitation L,osTransfer D n (A.excitation L)⟫_ℂ =
      (connected μ (probe k) n : ℂ)) ∧
    ∀ (a : Lattice 3) (n : ℕ),
      ‖⟪A.excitation L,(S).euclidean (a,n) (A.excitation L)⟫_ℂ‖ ≤ squarePrefactor k β *
        Real.exp (-(length₁ (a,n) : ℝ) / lengthBound β)
  rate : ∀ (f g : physical k) {P Q : Finset Point},
    OnSites P (pastTest f.val) → OnSites Q (futureTest g.val) → ∀ (a : Lattice 3) (n : ℕ),
    ‖⟪A.J L f,(S).euclidean (a,n) (A.J L g)⟫_ℂ - ⟪A.J L f,Ω⟫_ℂ * ⟪Ω,A.J L g⟫_ℂ‖ ≤
      2 * ‖pastTest f.val‖ * ‖futureTest g.val‖ * P.card *
        Real.exp (decayRate β * (radius Q + radius P + 1 : ℝ)) *
          Real.exp (-(length₁ (a,n) : ℝ) / lengthBound β)

theorem Reconstruction.euclideanOS (hk : 2 ≤ k) (hw : β ≤ Real.log (393/392) / 4) :
    EuclideanOS A L := by
  have h := L.hypercubic hw
  have hc : JointClustering (S) := by
    intro ι l a t he
    exact A.joint_clustering L hw a t he
  have hi := A.infiniteOS L hk
  refine ⟨hi,h,fun b => b.word_mean h,?_,?_,A.frame_pair L hw,A.frame_link_pair L hw,
    ⟨(S).vacuum_spectrum,hi.massive.joint_gap⟩,
    fun a t => (S).euclidean_gap hi.massive.clustering (a,t),@hc,JointClustering.spatial_eigen (@hc),
    ⟨A.excitation_ne L,A.excitation_orth L,A.excitation_time L,A.excitation_rate L hw⟩,
    A.joint_rate L hw⟩
  · intro b f n
    rw [b.pairing_reflected h]
    exact L.positive f n
  · intro b n
    rw [b.connectedPair_eq h,b.connectedPair_eq h]
    exact ⟨hi.plaquette_pos n,(L.massive.bounds _ _).2⟩

end Thermo

open Thermo

/-- Fixed lattice spacing, strong coupling. No candidate state, symmetry,
reconstruction or clustering hypothesis is required. -/
theorem sun_3d_euclidean_os {k : ℕ} [NeZero k] {β : ℝ} (hk : 2 ≤ k)
    (hb : 0 < β) (hw : β ≤ Real.log (393/392) / 4) :
    0 < Real.log 2 ∧ (0 < lengthBound β ∧ lengthBound β ≤ 2 / Real.log (5/2)) ∧
    ∃ (μ : ProbabilityMeasure (Config k)) (L : Limit hb id μ),
      DLR β μ ∧ (∀ ν, DLR β ν ↔ ν = μ) ∧
      (∀ c : ℂ, 0 < expect μ (fun w => ‖wilsonWord k mixedSquare w - c‖ ^ 2)) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A : Reconstruction μ H), EuclideanOS A L := by
  obtain ⟨μ,L,h,hu,_,_,_,hp,hl,_⟩ := sun_3d_dlr hk hb hw
  obtain ⟨H,ng,ip,cs,A,_⟩ := L.infiniteOS hk
  exact ⟨Real.log_pos (by norm_num),hl,μ,L,h,hu,hp,H,ng,ip,cs,A,A.euclideanOS L hk hw⟩

end YangMills.OS.SpatialGraph
