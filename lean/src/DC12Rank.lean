import DC12Catalog

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
variable {ι : Type} [BEq ι] [LawfulBEq ι] {B : List ι} {i j : ι}

theorem early (A B : List ι) (i : ι) : (A++B).idxOf i < A.length ↔ i ∈ A := by
  rw [List.idxOf_append]
  by_cases h : i ∈ A
  · exact ⟨fun _ => h,fun _ => by rw [ite_eq_left h]; exact List.idxOf_lt_length_of_mem h⟩
  · rw [ite_eq_right h]
    exact ⟨fun he => by omega,fun h' => (h h').elim⟩

theorem index_eq (hi : i ∈ B) (hj : j ∈ B) (eq : B.idxOf i = B.idxOf j) :
    i = j := by
  have u := List.idxOf_lt_length_of_mem hi
  have v := List.idxOf_lt_length_of_mem hj
  exact (List.getElem_idxOf u).symm.trans
    ((show B[B.idxOf i] = B[B.idxOf j] by simp only [eq]).trans (List.getElem_idxOf v))

end
end Erdos366.GroupOrder
