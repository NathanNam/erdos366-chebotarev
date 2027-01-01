import SK210Trial

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice

variable {A X S : Type} [Field A] {ι : S → Type} [Fintype S]
  [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]

/-- The full tensor norm at a single assignment. Only the marker radii are fixed.
The extra logarithmic charge counts the choices of one power at every sensor. -/
theorem norm226 (R : Rig A X ι) (σ : A →+* ℂ) (x : X) (z : Var X ι → ℂ)
    (m : S → ℝ) (α b : ℝ) (hb : 0 < b) (hm : ∀ i, 0 < m i)
    (hz : ∀ (i : S) (k : Fin (Nat.card X)),
      ‖z (.inr (i,k))‖ = Real.exp (-b * pen (m i * Real.exp (-2*α)) b k.val)) :
    (∑ᶠ k, ‖MvPolynomial.eval₂Hom σ z (R.trial.gears.coeff x k)‖ ^ 2) ≤
      Real.exp (2 * ((Fintype.card S : ℝ) * Real.log (Nat.card X) / 2 +
        b / 2 * ∑ i, (m i * Real.exp (-2*α)) * ‖R.signal σ (sig z) i x‖ ^ 2)) := by
  let q (i : S) := (m i * Real.exp (-2*α)) * ‖R.signal σ (sig z) i x‖ ^ 2
  have single (i : S) (k : Fin (Nat.card X)) :
      ‖MvPolynomial.eval₂Hom σ z (R.trial.coeff i k x)‖ ≤ Real.exp (b / 2 * q i) := by
    have hmark : ‖mark z i k‖ = Real.exp (-b * pen (m i * Real.exp (-2*α)) b k.val) := by
      unfold mark
      split
      · rename_i hk
        rw [norm_one, hk, pen_zero, mul_zero, Real.exp_zero]
      · exact hz i k
    rw [R.trial_eval, norm_mul, norm_pow, hmark]
    refine (pow_le (mul_pos (hm i) (Real.exp_pos _)) hb k.val (norm_nonneg _)).trans_eq ?_
    congr 1
    unfold q
    ring
  change (∑ᶠ k : S → Fin (Nat.card X),
    ‖MvPolynomial.eval₂Hom σ z (∏ i : S, R.trial.coeff i (k i) x)‖ ^ 2) ≤ _
  rw [finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ _k : S → Fin (Nat.card X), Real.exp (2 * (b / 2 * ∑ i, q i)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [map_prod, norm_prod, two_mul, Real.exp_add, ← sq, Finset.mul_sum, Real.exp_sum]
      exact pow_le_pow_left₀ (by positivity)
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => single i (k i))) 2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, mul_add (2 : ℝ),
        show (2 : ℝ) * (Fintype.card S * Real.log (Nat.card X) / 2) =
          Fintype.card S * Real.log (Nat.card X) by ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr Nat.card_pos)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.norm226
