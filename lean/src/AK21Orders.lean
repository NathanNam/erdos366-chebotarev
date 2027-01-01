import AK21Rows
import AJ21Split

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]

variable (q r : ι → ℕ) [Fintype ι]

def amount (j : ℕ) : ℝ := ∑ i, if r i = j then (q i : ℝ) else 0

theorem amount_zero (h : ∀ i, r i = 0) : amount q r 0 = orderSum q := by
  simp [amount,orderSum,h]

omit [Fintype ι] in
theorem member (b : Bool) (i : Side (testLast k r) b) : decide (r i.val = k) = b :=
  i.property

theorem amount_prefix (h : n < k) :
    amount q r n = amount (q ∘ Subtype.val) (r ∘ Subtype.val : Side (testLast k r) false → ℕ) n := by
  unfold amount
  rw [← Equiv.sum_comp (pick (testLast k r)) (fun i => if r i = n then (q i:ℝ) else 0),
    Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) rfl ?_).trans (add_zero _)
  apply Finset.sum_eq_zero
  intro i _
  have hi := of_decide_eq_true (member r true i)
  exact ite_eq_right (show r i.val ≠ n by omega)

theorem amount_last : amount q r k = sideOrder q (testLast k r) true := by
  unfold amount
  rw [← Equiv.sum_comp (pick (testLast k r)) (fun i => if r i = k then (q i:ℝ) else 0),
    Fintype.sum_sum_type]
  have z : (∑ i : Side (testLast k r) false, if r i.val = k then (q i.val:ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
    exact of_decide_eq_false (member r false i)
  refine (congrArg₂ (· + ·) z ?_).trans (zero_add _)
  unfold sideOrder
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (of_decide_eq_true (member r true i))

theorem amount_sum (h : ∀ i, r i < k) :
    ∑ j ∈ Finset.range k, amount q r j = orderSum q := by
  unfold amount
  rw [Finset.sum_comm]
  simp [orderSum, h]

end
end Erdos366.ManyBlocks

