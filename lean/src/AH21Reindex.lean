import AH21Cell

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer Erdos366.BlockFlag Erdos366.Cells Erdos366.Primary
open Global366 OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k r : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ)

def unchanged : Table A q γ E k := fun i => outer q pos D i

theorem unchanged_valid (h : ∀ i : Cell A false γ, Independent (location g q i) (outer q pos D i)) :
    Valid g q pos D (unchanged (A := A) (γ := γ) q pos D) := by
  intro j t
  have hl := local_independent _ t _ (h j)
  exact ⟨hl,hl,fun _ => rfl⟩

variable [Fintype β]
  (J : Cell A false γ → Layer.Slot p E → Type) [∀ i t, Fintype (J i t)]
  (u : ∀ i t, J i t → ℕ) (c : ∀ i t, J i t → Fin k → E)

/-- The new lists on aligned cells can have arbitrary indexing. Matching
orders and the level-zero span are conclusions of the positive level test. -/
theorem reindex_table
    (ho : ∀ i : Cell A false γ, Independent (location g q i) (outer q pos D i))
    (hn : ∀ i t, LinearIndependent E (c i t)) (hp : ∀ i t j, 0 < u i t j)
    (he : ∀ i t l, 0 < l →
      level E (localQ (location g q i) t (countAt q i)) l
        (rowsAt (location g q i) t (outer q pos D i)) =
      level E (u i t) l (c i t)) :
    ∃ C : Table A q γ E k, Valid g q pos D C ∧
      ∀ i t, ∃ e : Fibre (location g q i) t ≃ J i t,
        (∀ j, u i t (e j) = countAt q i j.val) ∧
        rowsAt (location g q i) t (C i) = c i t ∘ e := by
  have aux (a : Cell A false γ) (t : Layer.Slot p E) :=
    match_levels (localQ (location g q a) t (countAt q a)) (u a t)
      (rowsAt (location g q a) t (outer q pos D a)) (c a t)
      (fun j => j.val.property) (hp a t)
      (local_independent _ t _ (ho a)) (hn a t) (he a t)
  choose e hz hm using aux
  let C : Table A q γ E k := fun a j =>
    c a (location g q a j) (e a (location g q a j) ⟨j,rfl⟩)
  have eq (a : Cell A false γ) (t : Layer.Slot p E) :
      rowsAt (location g q a) t (C a) = c a t ∘ e a t := by
    funext j
    obtain ⟨j,rfl⟩ := j
    rfl
  refine ⟨C,?_,fun a t => ⟨e a t,hz a t,eq a t⟩⟩
  intro a t
  rw [eq]
  exact hm a t

end
end Erdos366.GraphLift
