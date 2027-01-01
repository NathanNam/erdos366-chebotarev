import B211Assemble

namespace Erdos366.Prices.LocalCost
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Laws NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Infinite places have total mass one, including the conjugate multiplicities. -/
theorem weights (K : Type) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (Place.inf v).weight) = 1 := by
  simpa only [mul_one] using
    (Torus.avg_places (fun _ : InfinitePlace K => (1 : ℝ))).symm.trans (Torus.average_const K 1)

/-- The archimedean height of the integral test obtained by clearing W.
The common integer contributes log N exactly once. -/
theorem height_scaled {K X A : Type} [Field K] [NumberField K] [Fintype X] [Field A]
    [CharZero A] [Algebra.IsAlgebraic ℚ A] (i : K →+* A) (L : Layout Plane X)
    (W : X → K) (hw : W ≠ 0) {N : ℕ} (hn : 0 < N) (hnw : (N : K) • W ≠ 0)
    (hint : ∀ x, IsIntegral ℤ ((N : K) * W x)) :
    hInfinity (liftTest i ⟨X, inferInstance, L, (N : K) • W, hnw, hint⟩) =
      Real.log N + ∑ v : InfinitePlace K, (Place.inf v).weight *
        Real.log (Other.placeNorm (.inf v) W) := by
  rw [height_formula]
  change (Module.finrank ℚ K : ℝ)⁻¹ *
      ∑ σ : K →+* ℂ, Real.log (Price.archEu (.mk σ) ((N : K) • W)) = _
  rw [Torus.avg_places (fun v : InfinitePlace K => Real.log (Price.archEu v ((N : K) • W)))]
  have h (v : InfinitePlace K) : Real.log (Price.archEu v ((N : K) • W)) =
      Real.log N + Real.log (Other.placeNorm (.inf v) W) := by
    rw [Price.archEu_smul, InfinitePlace.map_natCast,
      Real.log_mul (Nat.cast_ne_zero.mpr hn.ne') (Price.archEu_pos v hw).ne']
    rfl
  simp_rw [h, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, weights, one_mul]

end
end Erdos366.Prices.LocalCost
