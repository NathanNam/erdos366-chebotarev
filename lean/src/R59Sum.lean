import R59Bound

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

omit [∀ i, Nonempty (Z i)] in
theorem bare_le (P : PlanePrice v) (a b : Plane) (g : D → ∀ i, Z i)
    (B : I → Finset Plane) (hh : (wordsOf h).Nonempty) :
    cost P a b g B ∅ h ≤
    P.real ((Layout.wire a b D).pow k) (slice Prod.fst k h (wire D K)) := by
  have hu : P.val ((layout a b D Z B).pow k) (slice label k h (standard g B K ∅)) ≤
      P.val ((Layout.wire a b D).pow k) (slice Prod.fst k h (wire D K)) :=
    P.val_le_of_pull (bare_local a b) (bare_value g)
  rw [P.val_eq_real _ (slice_ne g ∅ hh)] at hu
  exact WithBot.coe_le_coe.mp (hu.trans (P.val_le_real _ _))

theorem cost_le (P : PlanePrice v) (a b : Plane) (g : D → ∀ i, Z i)
    (B : I → Finset Plane) (s : Finset I) (hh : (wordsOf h).Nonempty) :
    cost P a b g B s h ≤
    P.real ((Layout.wire a b D).pow k) (slice Prod.fst k h (wire D K)) +
      k * ∑ i ∈ s, fee a b Z B i := by
  induction s using Finset.induction_on with
  | empty => simpa using bare_le P a b g B hh
  | @insert i s hi ih =>
    refine (charge P a b g B s i hh).trans ((add_le_add ih le_rfl).trans_eq ?_)
    rw [Finset.sum_insert hi]
    ring

end
end Erdos366.Rear
