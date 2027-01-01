import AK21Terms

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]

variable [NumberField E] [IsGalois ℚ E] (P : Plan k m) (w : Fin n → ℝ)
  (φ : S →+* (prism p).R E) (X : Bases S P) (Y : UnitBasis S n)
  (τ : ι → Layer.Slot p E) (q r : ι → ℕ) (c : ι → Fin (m+n) → E) [Fintype ι]
local notation "s₀" => testLast k r

theorem append_sum (t : ℕ → ℝ) (u : ℝ) :
    sumCost (P.snoc w) φ (X,Y) τ q r c t u =
      sumCost P φ X (τ ∘ Subtype.val) (q ∘ Subtype.val) (r ∘ Subtype.val) (front s₀ c) t u +
      (lastValue τ q s₀ c (outside φ Y.val Y.property) w u + u*t k*sideOrder q s₀ true) := by
  unfold sumCost
  rw [Finset.sum_range_succ]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
  · intro j hj
    have hn := Finset.mem_range.mp hj
    rw [amount_prefix q r hn]
    exact congrArg (· + _) (ite_eq_right hn.ne)
  · rw [amount_last]
    exact congrArg (· + _) (ite_eq_left rfl)

end
end Erdos366.ManyBlocks

