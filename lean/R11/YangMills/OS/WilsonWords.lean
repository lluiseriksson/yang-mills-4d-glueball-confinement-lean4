import YangMills.OS.WilsonComplexCorrelation
import YangMills.OS.WilsonBoundaryDecay

/-! # Finite oriented link words and their supports -/

noncomputable section
namespace YangMills.OS.SpatialGraph.Thermo
open MeasureTheory TwoSided
open scoped WilsonCylinder
set_option synthInstance.maxSize 4096

variable {k : ℕ} [NeZero k] {S : Finset Point} {F : C(Config k,ℂ)}

def OnSitesℂ (S : Finset Point) (F : Config k → ℂ) : Prop :=
  ∀ w v, (∀ x ∈ S, read w x = read v x) → F w = F v

omit [NeZero k] in
theorem OnSitesℂ.real (h : OnSitesℂ S F) : OnSites S (realPart F) :=
  fun w v he => congrArg Complex.re (h w v he)

omit [NeZero k] in
theorem OnSitesℂ.imag (h : OnSitesℂ S F) : OnSites S (imagPart F) :=
  fun w v he => congrArg Complex.im (h w v he)

/-- An inverse letter uses the same positive link with reversed orientation.
The direction `none` denotes time, and `some i` denotes spatial direction i. -/
structure Letter where
  site : Point
  direction : Option (Fin 3)
  positive : Bool

def Letter.eval (l : Letter) (w : Config k) : Color k :=
  let b := read w l.site
  let u := match l.direction with
    | none => b.2
    | some i => b.1 i
  if l.positive then u else u⁻¹

@[fun_prop] theorem Letter.continuous (l : Letter) : Continuous (l.eval (k := k)) := by
  rcases l with ⟨z,_|i,_|_⟩
  · exact (continuous_read (k := k) z).snd.inv
  · exact (continuous_read (k := k) z).snd
  · exact ((continuous_apply i).comp (continuous_read (k := k) z).fst).inv
  · exact (continuous_apply i).comp (continuous_read (k := k) z).fst

def transport : List Letter → Config k → Color k
  | [], _ => 1
  | l :: ls, w => l.eval w * transport ls w

@[fun_prop] theorem continuous_transport (ls : List Letter) :
    Continuous (transport (k := k) ls) := by
  induction ls with
  | nil => exact continuous_const
  | cons l ls ih => exact l.continuous.mul ih

def footprint (ls : List Letter) : Finset Point := (ls.map Letter.site).toFinset

/-- Normalized complex trace of a finite oriented word. In particular
one can use the ordered links of any closed lattice path. -/
def wilsonWord (k : ℕ) [NeZero k] (ls : List Letter) : C(Config k,ℂ) :=
  ⟨fun w => (transport ls w).val.trace / k,
    ((continuous_trace_sub k).comp (continuous_transport ls)).div_const _⟩

theorem word_local (k : ℕ) [NeZero k] (ls : List Letter) :
    OnSitesℂ (footprint ls) (wilsonWord k ls) := by
  intro w v h
  have he : transport ls w = transport ls v := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have hl := h l.site (by simp [footprint])
      have ht := ih (fun z hz => h z (by simp [footprint] at hz ⊢; exact Or.inr hz))
      simp only [transport,Letter.eval,hl,ht]
  simp only [wilsonWord,ContinuousMap.coe_mk,he]

end YangMills.OS.SpatialGraph.Thermo
