import DB12Entry

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases
open Erdos366.UniformStep (width Fits)
variable {β E : Type} [Field E] [NumberField E] {H : ℕ}

theorem join_image {α : Type} {pos wid : α → ℝ} {A : List α}
    {x : Fin H → ℝ} {T a b : ℝ} (ordered : Exact pos wid A a b)
    (f : α → Raw H β E) (starts : ∀ r ∈ A, x (f r).1 + log (f r).2.lo = pos r)
    (widths : ∀ r ∈ A, width (f r).2 = wid r) :
    Joins x T (A.map f) a b := by
  induction A generalizing a with
  | nil => exact ordered
  | cons r rs ih =>
    obtain ⟨eq,tail⟩ := ordered
    rw [List.map_cons,Joins,widths r List.mem_cons_self]
    refine ⟨⟨0,?_⟩, ih tail (fun t ht => starts t (List.mem_cons_of_mem _ ht))
      (fun t ht => widths t (List.mem_cons_of_mem _ ht))⟩
    rw [starts r List.mem_cons_self,eq,Int.cast_zero,zero_mul,add_zero]

theorem in_stock {α : Type} {P : List α} {U : List Piece} {r : α ⊕ Piece}
    (m : r ∈ stock P U) : (∃ b ∈ P, r = Sum.inl b) ∨ (∃ b ∈ U, r = Sum.inr b) := by
  rcases List.mem_append.mp m with a|a <;> obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a
  · exact Or.inl ⟨b,hb,rfl⟩
  · exact Or.inr ⟨b,hb,rfl⟩

end
end Erdos366.CommonCuts
