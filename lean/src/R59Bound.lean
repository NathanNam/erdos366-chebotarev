import R59Diagonal
import R59Base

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

def cost (P : PlanePrice v) (a b : Plane) (g : D → ∀ i, Z i)
    (B : I → Finset Plane) (s : Finset I) (h : D → Fin (k+1)) : ℝ :=
  P.real ((layout a b D Z B).pow k) (slice label k h (standard g B K s))

theorem charge (P : PlanePrice v) (a b : Plane) (g : D → ∀ i, Z i)
    (B : I → Finset Plane) (s : Finset I) (i : I) (hh : (wordsOf h).Nonempty) :
    cost P a b g B (insert i s) h ≤ cost P a b g B s h + k * fee a b Z B i := by
  have hstep := Tap.many_le P.ultra (fromLibrary P) _ _ _
    (Finset.insert_nonempty a {b}) (readable (h := h) (K := K) (B := B) g a b s i) (B i)
  have hl : P.val ((layout a b D Z B).pow k)
      (slice label k h (standard g B K (insert i s))) ≤
      Tap.many (fromLibrary P) ((layout a b D Z B).pow k)
        (slice label k h (standard g B K s)) (leftWord g i) (B i) :=
    P.val_le_of_pull (diagonal_local a b i) (add_records g s i)
  have hw : circleWidth {a,b} = dist a b := by rw [circleWidth_eq_flat,Flat.Cap.width_pair]
  have hn : Nat.card (Fin k → Z i) = Nat.card (Z i) ^ k := by
    simp [Nat.card_eq_fintype_card]
  have hq := hl.trans hstep
  change _ ≤ P.val _ _ + _ at hq
  rw [P.val_eq_real _ (slice_ne g (insert i s) hh),P.val_eq_real _ (slice_ne g s hh),
    ← WithBot.coe_add,WithBot.coe_le_coe,hw,hn,Nat.cast_pow,Real.log_pow] at hq
  unfold cost fee
  rw [mul_left_comm (k:ℝ)]
  exact hq

end
end Erdos366.Rear
