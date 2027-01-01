import Q18Slot
import Q18Walk

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Erdos366.Layer
open scoped Classical

variable {p : Nat.Primes} {E : Type} [Field E] [Infinite E]
variable {ι : Type} [Fintype ι] {m : ℕ}
    (τ : ι → Slot p E) (t : Slot p E) (q : ι → ℕ)

def off (b c : ι → Fin m → E) : Prop :=
  ∀ i, τ i ≠ t → c i = b i

omit [Infinite E] [Fintype ι] in
theorem graft_off (b c : ι → Fin m → E) (h : off τ t b c) :
    graft τ t b (fun j => c j.val) = c := by
  funext j
  unfold graft
  split
  · rfl
  · exact (h _ ‹_›).symm

abbrev localQ (j : Fibre τ t) := q j.val

/-- A valuation rule on an entire list implies the determinant law on one
slot even in the presence of requests at other slots. -/
theorem via_slot (W : (ι → Fin m → E) → ℝ)
    (step : ∀ b c, Independent τ b → Independent τ c →
      ∀ (i : ι) (d : ι → E), d i ≠ 0 → (∀ j, q j < q i → d j = 0) →
      (∀ j, τ j ≠ τ i → d j = 0) → (∀ j, j ≠ i → c j = b j) →
      c i = ∑ j, d j • b j → W c = W b + (q i:ℝ) * increment (τ i) (d i))
    (b c : ι → Fin m → E) (hb : Independent τ b) (ho : off τ t b c)
    (h : Moves E (localQ τ t q) (fun j => b j.val) (fun j => c j.val)) :
    W c = W b + increment t
      (multDet E (localQ τ t q) (fun j => b j.val) (fun j => c j.val)) := by
  let L := fun z => W (graft τ t b z)
  suffices G : L (fun j => c j.val) = L (fun j => b j.val) + increment t
      (multDet E (localQ τ t q) (fun j => b j.val) (fun j => c j.val)) by
    simpa only [L,graft_self,graft_off τ t b c ho] using G
  refine filtered_total t _ L ?_ _ _ h
  intro a z haz i d hd hq he hi
  have r := step _ _ (graft_ok τ t b hb a haz.1) (graft_ok τ t b hb z haz.2.1)
    i.val (pad τ t d) ((pad_eq τ t d i).symm ▸ hd)
  have ord : ∀ j, q j < q i.val → pad τ t d j = 0 := by
    intro j hj
    unfold pad
    split
    · exact hq _ hj
    · rfl
  have away : ∀ j, τ j ≠ τ i.val → pad τ t d j = 0 := by
    rw [i.property]
    intro j hj
    rw [pad,dite_eq_right hj]
  have eq : ∀ j, j ≠ i.val → graft τ t b z j = graft τ t b a j := by
    intro j hj
    unfold graft
    split
    · exact he _ fun e => hj (congrArg Subtype.val e)
    · rfl
  have val : graft τ t b z i.val = ∑ j, pad τ t d j • graft τ t b a j := by
    rw [pad_sum,graft,dite_eq_left i.property]
    exact hi
  have hh := r ord away eq val
  rw [pad_eq,i.property] at hh
  exact hh
end
end Erdos366.Flag
