import SK158RankUpper
import SK158RankLower
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Erdos366.Skeleton.Depths Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000


/-- The number of last pivots in each block is the number of rows
assigned there. The leading restrictions are independent within each block. -/
theorem blockPivotCard {K I H : Type} [Field K] [Fintype I] [Fintype H] {N : ℕ}
    (V : Submodule K (Fin N → K)) (r : I → Fin N → K) (f : I → H) (c : Fin N → H)
    (π : H → ℕ) (hπ : Function.Injective π)
    (hc : ∀ i j, π (c i) < π (c j) → i < j)
    (hs : Submodule.span K (Set.range r) = V)
    (hz : ∀ i j, π (f i) < π (c j) → r i j = 0)
    (hi : ∀ h, LinearIndependent K
      (fun i : {i // f i = h} => fun j : {j // c j = h} => r i.val j.val)) (h : H) :
    ((pivots V).filter (fun j => c j = h)).card = Fintype.card {i // f i = h} := by
  have lower (k : H) (_ : k ∈ univ) :=
    lastPivotLower V r f c π hπ hc hs hz hi k
  symm
  refine (sum_eq_sum_iff_of_le lower).mp (le_antisymm (sum_le_sum lower) ?_) h (mem_univ h)
  simp_rw [Fintype.card_subtype]
  simp only [Finset.card_filter]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simpa using lastPivotUpper V r hs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blockPivotCard
