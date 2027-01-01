import AL21Tables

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

theorem cut_sum {α : Type} [Fintype α] (d : α → Prop) [DecidablePred d] (f : α → ℝ) :
    ∑ i : {j // d j}, f i.val = ∑ i, if d i then f i else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype d (fun i => if d i then f i else 0)]
  have hz : ∑ i : {j // ¬ d j}, (if d i.val then f i.val else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right i.property
  rw [hz,add_zero]
  exact Finset.sum_congr rfl fun i _ => (ite_eq_left i.property).symm

def listOrder (B : Batch E m) (j : ℕ) :=
  ∑ z : Idx B, if labels B z = j then (orders B z : ℝ) else 0

variable {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
    (C : Table A q γ E m) (r : Allocation A q γ)
    (i : Cell A false γ) (t : Layer.Slot p E) [Fintype β]

theorem slot_count (B : Batch E m) (h : Matches g q i C r t B) (j : ℕ) :
    listOrder B j =
      ∑ z, if location g q i z = t then (if r i z = j then (countAt q i z : ℝ) else 0) else 0 := by
  obtain ⟨e,hq,_,hr⟩ := h
  unfold listOrder
  rw [← Equiv.sum_comp e (fun z => if labels B z = j then (orders B z:ℝ) else 0),
    ← cut_sum (fun z => location g q i z = t)
      (fun z => if r i z = j then (countAt q i z:ℝ) else 0)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hq,hr]

end
end Erdos366.SourceLists

