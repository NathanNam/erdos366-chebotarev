import DB12Slots

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical

theorem index_slots {ι : Type} {A : Set ι} {F : ℕ} (U : List ι) (m : ℕ)
    (mem : ∀ b ∈ A, b ∈ U) (card : U.length ≤ F) :
    ∃ a : ι → Fin (m+1+F), Set.InjOn a A ∧ ∀ b ∈ A, m < (a b).val := by
  let a : ι → Fin (m+1+F) := fun b => if h : b ∈ U then
    ⟨m+1+U.idxOf b, Nat.add_lt_add_left ((List.idxOf_lt_length_of_mem h).trans_le card) _⟩
    else ⟨0,by omega⟩
  have eq : ∀ b ∈ A, (a b).val = m+1+U.idxOf b := by
    intro b hb
    simp only [a,dite_eq_left (mem b hb)]
  refine ⟨a,?_,fun b hb => by rw [eq b hb]; omega⟩
  intro b hb c hc he
  have E := congrArg Fin.val he
  rw [eq b hb,eq c hc] at E
  have q := Nat.add_left_cancel E
  have ub := List.idxOf_lt_length_of_mem (mem b hb)
  have uc := List.idxOf_lt_length_of_mem (mem c hc)
  exact (List.getElem_idxOf ub).symm.trans
    ((show U[U.idxOf b] = U[U.idxOf c] by simp only [q]).trans (List.getElem_idxOf uc))

end
end Erdos366.CommonCuts
