import AL21Count
import AL21Realize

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
variable {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ) (F : Data p E m)
    (color : ℝ → γ) (C : Table A q γ E m) (r : Allocation A q γ)
    [Fintype β]

def sumOrders (j : ℕ) (x : ℝ) : ℝ :=
  ∑ v ∈ Finset.univ.image g, listOrder (F v x) j

theorem read_count (h : Represents g q F color C r) (i : Cell A false γ) (u : ℝ)
    (hu : u ∈ piece color i) (s : ℤ) (j : ℕ) :
    sumOrders g F j ((p.val:ℝ)^s*u) =
      ∑ z : Live q i, if z.val.val.1 = s then
        (if r i z = j then (countAt q i z:ℝ) else 0) else 0 := by
  have hs (v : Fontaine.Branch p E) : listOrder (F v ((p.val:ℝ)^s * u)) j =
      ∑ z, if location g q i z = (s,v) then
        (if r i z = j then (countAt q i z:ℝ) else 0) else 0 :=
    slot_count g q C r i (s,v) _ (h i u hu (s,v)) j
  unfold sumOrders
  simp only [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single_of_mem (g z.val.val.2) (Finset.mem_image_of_mem g (Finset.mem_univ _))]
  · simp [location,slot]
  · intro b _ hb
    exact ite_eq_right (fun he => hb (congrArg Prod.snd he).symm)

end
end Erdos366.SourceLists

