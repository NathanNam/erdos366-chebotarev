import AL21Levels

namespace Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory
variable {p : Nat.Primes} {E ι β γ : Type} [Field E] {k m n : ℕ}
variable {A : Family p β} (P : Plan k m) (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin n) (D : Fin n → Fin m → 𝓞 E) (F : Data p E m)

variable [Fintype β]
theorem empty_slot (h : Conditions P g q pos D F A)
    (i : Cell A false γ) (t : Layer.Slot p E)
    (u : ℝ) (hu : u ∈ Cells.base p) (hp : pattern A u = i.val)
    (he : ¬ Nonempty (Fibre (location g q i) t)) :
    readList F u t = [] := by
  obtain ⟨hf,hl⟩ := at_sample P g q pos D F i u t hu hp h
  have hs := h t.2 ((p.val:ℝ)^t.1 * u)
    (mul_pos (zpow_pos (by exact_mod_cast p.property.pos) _) (zero_lt_one.trans_le hu.1))
  obtain ⟨e,_,_⟩ := match_levels (localQ (location g q i) t (countAt q i))
    (orders (readList F u t)) (rowsAt (location g q i) t (outer q pos D i))
    (coeffs (readList F u t)) (fun j => j.val.property) hs.2.2.1 hf hs.2.1 hl
  apply List.length_eq_zero_iff.mp
  by_contra! hn
  exact he ⟨e.symm ⟨0,Nat.pos_of_ne_zero hn⟩⟩

theorem same_list (h : Conditions P g q pos D F A)
    (i : Cell A false γ) (t : Layer.Slot p E)
    (u x : ℝ) (hu : u ∈ Cells.base p) (hp : pattern A u = i.val)
    (hx : x ∈ Cells.base p) (hx' : pattern A x = i.val)
    (hs : ∀ z : i.val, F (g z.val.2) ((p.val:ℝ)^z.val.1 * x) =
        F (g z.val.2) ((p.val:ℝ)^z.val.1 * u)) :
    readList F x t = readList F u t := by
  by_cases he : Nonempty (Fibre (location g q i) t)
  · obtain ⟨⟨z,rfl⟩⟩ := he
    exact hs z.val
  · rw [empty_slot P g q pos D F h i t x hx hx' he,empty_slot P g q pos D F h i t u hu hp he]

end
end Erdos366.SourceLists

