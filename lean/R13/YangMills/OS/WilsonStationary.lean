import YangMills.OS.WilsonPathCut

/-!
# Consistency of stationary Wilson windows

Integrating an unused outer layer returns the Perron factor. The cut
formula is exactly the normalized path integral translated from the
left endpoint. The padding outside the observed interval is immaterial.
-/

noncomputable section
namespace YangMills.OS.SpatialGraph
open MeasureTheory Slice WilsonSlab TwoSided
open scoped WilsonCylinder

variable (G : SpatialGraph) {k : ℕ} [NeZero k] {β : ℝ} (hb : 0 ≤ β)

def forward (n : ℕ) (p : G.History k n) : G.Paths k :=
  glue p.1 1 (pad p.2)

@[fun_prop] theorem continuous_forward (n : ℕ) : Continuous (G.forward (k := k) n) :=
  continuous_glue continuous_fst continuous_const ((continuous_pad _).comp continuous_snd)

theorem cut_zero (n : ℕ) (F : G.Paths k → ℝ) (hf : Continuous F) :
    G.cut hb 0 n F = ∫ p, F (G.forward n p) ∂G.pathGibbs k hb n := by
  let R := G.ground k hb
  have he (p : G.History k n) :
      (Real.exp (G.vacuumLog hb n p) / R.eigenvalue^n) • F (G.forward n p) =
      R.ψ.val p.1 * G.weight hb n p * F (G.forward n p) := by
    rw [G.vacuum_density,smul_eq_mul,weight]
    unfold R
    ring
  rw [pathGibbs,integral_tilted,G.graph_partition]
  conv_rhs => arg 2; ext p; exact he p
  rw [integral_prod (fun p => R.ψ.val p.1 * G.weight hb n p * F (G.forward n p))
    (test_integrable (by fun_prop))]
  have hp (u : G.Layers k 0) : pad u = 1 := by funext i; simp [pad]
  have hw (x : G.Links k) (u : G.Layers k 0) : G.weight hb 0 (x,u) = R.ψ.val x := by
    simp [weight,pathLog,last,R]
  simp [cut,hp,hw,forward]

theorem cut_path (l r : ℕ) (F : G.Paths k → ℝ) (hf : Continuous F) :
    G.cut hb l r F = ∫ p, F (move l (G.forward (r+l) p)) ∂G.pathGibbs k hb (r+l) := by
  induction l generalizing r F with
  | zero =>
    simpa [move] using G.cut_zero hb r F hf
  | succ l ih =>
    rw [← G.cut_move hb l r F hf, ih (r+1) (fun w => F (move 1 w)) (hf.comp (continuous_move 1)),
      show r + 1 + l = r + (l+1) by omega]
    have e (w : G.Paths k) : move 1 (move l w) = move (↑(l+1 : ℕ)) w := by
      simp only [move,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : ℤ)]
    simp_rw [e]

abbrev Tails (k : ℕ) := ℕ → G.Frame k × G.Links k

def rayIntegral (n : ℕ) (x : G.Links k) (f : G.Tails k → ℝ) : ℝ :=
  ∫ u, G.weight hb n (x,u) * f (pad u) ∂G.layerHaar k n

theorem ray_succ (n : ℕ) (x : G.Links k) (f : G.Tails k → ℝ) (hf : Continuous f) :
    G.rayIntegral hb (n+1) x f =
    ∫ z, (G.ground k hb).eigenvalue⁻¹ * Real.exp (G.layerLog β x z) *
      G.rayIntegral hb n z.2 (fun u => f (prepend z u)) ∂(vertexHaar G.V k).prod (G.μ k) := by
  unfold rayIntegral
  rw [G.layers_succ (n := n) (fun u => G.weight hb (n+1) (x,u) * f (pad u))
    (by fun_prop)]
  simp only [G.weight_cons,pad_cons,mul_assoc,integral_const_mul]

theorem ray_one (n : ℕ) (x : G.Links k) :
    G.rayIntegral hb n x (fun _ => 1) = (G.ground k hb).ψ.val x := by
  let R := G.ground k hb
  have h : R.act R.ψ = R.ψ := Subtype.ext (R.fixed.trans (one_smul _ _))
  have hi (m : ℕ) : (R.act ^ m) R.ψ = R.ψ := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,h]
  simp only [rayIntegral,weight,mul_one,mul_assoc,integral_const_mul]
  rw [G.layers_integral hb R.ψ,hi,inv_mul_cancel_left₀ (pow_ne_zero _ R.scale_pos.ne')]

/-- Equality of the marginals on every initial segment. -/
theorem ray_restrict {m n : ℕ} (hm : m ≤ n) (x : G.Links k) (f : G.Tails k → ℝ)
    (hf : Continuous f) (hl : ∀ u v, (∀ i < m, u i = v i) → f u = f v) :
    G.rayIntegral hb n x f = G.rayIntegral hb m x f := by
  induction m generalizing n x f with
  | zero =>
    have h : f = fun _ => f 1 := funext fun u => hl u 1 (by simp)
    have he (d : ℕ) : G.rayIntegral hb d x (fun _ => f 1) = (G.ground k hb).ψ.val x * f 1 := by
      rw [← G.ray_one hb d x]
      simp only [rayIntegral,mul_one,integral_mul_const]
    rw [h,he,he]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [G.ray_succ hb n x f hf,G.ray_succ hb m x f hf]
      apply integral_congr_ae
      filter_upwards [] with z
      congr 1
      refine ih (Nat.le_of_succ_le_succ hm) z.2 _ (hf.comp ?_) ?_
      · apply continuous_pi
        intro i
        cases i with
        | zero => exact continuous_const
        | succ i => exact continuous_apply i
      · intro u v huv
        apply hl
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact huv i (Nat.lt_of_succ_lt_succ hi)

end YangMills.OS.SpatialGraph
