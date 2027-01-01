import Q18Defs

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Erdos366.Layer
open scoped Classical

variable {p : Nat.Primes} {E : Type} [Field E]
variable {ι : Type} {m : ℕ} (τ : ι → Slot p E) (t : Slot p E)
abbrev Fibre (τ : ι → Slot p E) (t : Slot p E) := {i // τ i = t}

def graft (b : ι → Fin m → E) (z : Fibre τ t → Fin m → E) (j : ι) : Fin m → E :=
  if h : τ j = t then z ⟨j,h⟩ else b j

theorem graft_self (b : ι → Fin m → E) : graft τ t b (fun i => b i.val) = b := by
  funext j
  unfold graft
  split <;> rfl

theorem graft_ok (b : ι → Fin m → E) (hb : Independent τ b)
    (z : Fibre τ t → Fin m → E) (hz : LinearIndependent E z) :
    Independent τ (graft τ t b z) := by
  intro i
  by_cases hi : τ i = t
  · subst t
    have e : (fun j : {h // τ h = τ i} => graft τ (τ i) b z j.val) = z := by
      funext j
      rw [graft,dite_eq_left j.property]
    rw [e]
    exact hz
  · have e : (fun j : {h // τ h = τ i} => graft τ t b z j.val) =
        (fun j : {h // τ h = τ i} => b j.val) := by
      funext j
      rw [graft,dite_eq_right (j.property.symm ▸ hi : τ j.val ≠ t)]
    rw [e]
    exact hb i

def pad (d : Fibre τ t → E) (j : ι) : E :=
  if h : τ j = t then d ⟨j,h⟩ else 0

theorem pad_eq (d : Fibre τ t → E) (i : Fibre τ t) : pad τ t d i.val = d i := by
  rw [pad,dite_eq_left i.property]

theorem pad_sum [Fintype ι] (b : ι → Fin m → E) (z : Fibre τ t → Fin m → E)
    (d : Fibre τ t → E) :
    ∑ j, pad τ t d j • graft τ t b z j = ∑ j, d j • z j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => τ j = t)
    (fun j => pad τ t d j • graft τ t b z j)]
  have e : ∑ j : {j // ¬ τ j = t}, pad τ t d j.val • graft τ t b z j.val = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [pad,dite_eq_right j.property,zero_smul]
  rw [e,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [pad_eq,graft,dite_eq_left j.property]

end
end Erdos366.Flag
