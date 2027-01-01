import SpliceCompose
import SplicePad
import SplicePull

/-! The new lines split from the old central priority. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

variable {I S J : Type} [Fintype J] (r : Option S → ℕ) (up : Bool)

def blockRank (I : Type) (r : Option S → ℕ) : I ⊕ S → ℕ :=
  Sum.elim (fun _ => r none) (fun s => r (some s))

def index (up : Bool) (j : Option J) : ℕ :=
  match j with
  | none => if up then Fintype.card J else 0
  | some x => (Fintype.equivFin J x).val + if up then 0 else 1

theorem index_le (x : Option J) : index up x ≤ Fintype.card J := by
  cases x <;> cases up <;> simp only [index, Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem index_inj : Function.Injective (index (J:=J) up) := by
  rintro (_|a) (_|b) h
  · rfl
  · cases up <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] at h <;> omega
  · cases up <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] at h <;> omega
  · simp only [index, Nat.add_right_cancel_iff] at h
    exact congrArg some ((Fintype.equivFin J).injective (Fin.ext h))

def parent : Option (S ⊕ J) → Option S
  | some (.inl s) => some s
  | _ => none

def child : Option (S ⊕ J) → Option J
  | some (.inr j) => some j
  | _ => none

def nextRank (r : Option S → ℕ) (up : Bool) (a : Option (S ⊕ J)) :=
  r (parent a) * (Fintype.card J + 1) + index up (child a)

theorem stable {a b : Option (S ⊕ J)}
    (h : nextRank r up a ≤ nextRank r up b) : r (parent a) ≤ r (parent b) := by
  by_contra! hs
  have hx := Nat.mul_le_mul_right (Fintype.card J + 1) (show r (parent b) + 1 ≤ r (parent a) from hs)
  rw [Nat.add_mul,one_mul] at hx
  have hu := index_le up (child b)
  unfold nextRank at h
  omega

theorem next_inj (hr : Function.Injective r) :
    Function.Injective (nextRank (J:=J) r up) := by
  intro a b h
  have hp := hr (le_antisymm (stable r up h.le) (stable r up h.ge))
  unfold nextRank at h
  rw [hp] at h
  have hc := index_inj up (Nat.add_left_cancel h)
  rcases a with (_|(_|_)) <;> rcases b with (_|(_|_)) <;> simp_all [parent,child]

def localRank (I J : Type) [Fintype J] (up : Bool) := blockRank I (index (J:=J) up)

theorem sides (i : I) (j : J) :
    if up then localRank I J up (.inr j) < localRank I J up (.inl i)
    else localRank I J up (.inl i) < localRank I J up (.inr j) := by
  cases up <;> simp [localRank,blockRank,index]

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms next_inj
#print axioms sides
