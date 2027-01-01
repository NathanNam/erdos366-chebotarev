import R59Factors

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane}

/-- The full product alphabet earns the sum of the single-variable
increments exactly, allowing repeated sites and an empty index set. -/
theorem full_price [Fintype I] [Fintype D] [Nonempty D]
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] (P : PlanePrice v)
    (a b : Plane) (g : D ≃ (∀ i, Z i)) (B : I → Finset Plane) :
    P.val (layout a b D Z B) (standard g B K Finset.univ) =
      ↑(twoSite P a b D + ∑ i, fee a b Z B i) := by
  have hn (i : I) (_ : i ∈ Finset.univ) : (Nat.card (Z i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he : twoSite P a b D + ∑ i, fee a b Z B i =
      ∑ i, circleWidth ({a,b} ∪ B i) * Real.log (Nat.card (Z i)) := by
    unfold twoSite FlexPrice.real
    rw [P.val_wire,Flat.Cap.width_pair,WithBot.unbotD_coe,Nat.card_congr g,
      Nat.card_pi,Nat.cast_prod,Real.log_prod hn, Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold fee
    ring
  rw [he,WithBot.coe_sum,P.val_equiv (separate g B) (local_separate g B a b)
    (standard_product g K), P.val_tpi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.val_shared,leg_image,circleWidth_eq_flat]

end
end Erdos366.Rear
