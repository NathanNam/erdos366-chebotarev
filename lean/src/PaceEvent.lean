import PaceClip

/-! Select an index whenever some piece in the class changes there. -/
namespace Global366.SlotEnergy.Component.Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

structure Event (C : Type) where
  who : C
  up : Bool
  l : ℕ
  h : ℕ

variable {S C : Type} {n : ℕ}
abbrev State (S : Type) (n : ℕ) := S → Fin (n+1) → ℕ
namespace Event
variable (e : Event C) (p : S → Spec) (cl : S → C)

def input (n : ℕ) (z : S) := (p z).clip n e.l (if e.up then e.l else e.h)
def output (n : ℕ) (z : S) := (p z).clip n (if e.up then e.l else e.h) e.h
def exterior (n : ℕ) (z : S) :=
  if e.up then (p z).bottom n e.l else (p z).ceiling n e.h

def Selected (n : ℕ) (i : Fin (n+1)) : Prop :=
  ∃ z, cl z = e.who ∧ e.input p n z i ≠ e.output p n z i

abbrev Aux (n : ℕ) := {i : Fin (n+1) // e.Selected p cl n i}

def offer (n : ℕ) (z : S) (i : Fin (n+1)) :=
  if cl z = e.who then e.output p n z i else e.exterior p n z

def auxIn (n : ℕ) (z : S) (j : e.Aux p cl n) := e.offer p cl n z j.val

def advance (v : State S n) : State S n := fun z i =>
  if e.Selected p cl n i then
    if e.up then max (v z i) (e.offer p cl n z i) else min (v z i) (e.offer p cl n z i)
  else v z i

def auxOut (v : State S n) (z : S) (j : e.Aux p cl n) :=
  if e.up then min (v z j.val) (e.auxIn p cl n z j)
  else max (v z j.val) (e.auxIn p cl n z j)

structure Ready (v : State S n) : Prop where
  ordered : e.l ≤ e.h
  bounded : e.h ≤ n/2
  own : ∀ z, cl z = e.who → v z = e.input p n z
  guard : ∀ z, cl z ≠ e.who → ∀ i,
    if e.up then e.exterior p n z ≤ v z i else v z i ≤ e.exterior p n z

variable {e p cl} {v : State S n}

theorem inside (r : e.Ready p cl v) {z : S} (hz : cl z = e.who) (i : Fin (n+1)) :
    if e.up then v z i ≤ e.output p n z i else e.output p n z i ≤ v z i := by
  rw [r.own z hz]
  cases h : e.up
  · simpa only [input,output,h,Bool.false_eq_true,ite_false] using (p z).down n r.ordered i
  · simpa only [input,output,h,ite_true] using (p z).up n r.ordered i

theorem advance_own (r : e.Ready p cl v) {z : S} (hz : cl z = e.who) :
    e.advance p cl v z = e.output p n z := by
  funext i
  have h := inside r hz i
  by_cases hi : e.Selected p cl n i
  · simp only [advance,hi,ite_true,offer,hz]
    cases hu : e.up <;> simp [hu] at h ⊢ <;> omega
  · have he : e.input p n z i = e.output p n z i :=
      Classical.byContradiction fun hn => hi ⟨z,hz,hn⟩
    simp only [advance,hi,ite_false,r.own z hz,he]

theorem advance_away (r : e.Ready p cl v) {z : S} (hz : cl z ≠ e.who) :
    e.advance p cl v z = v z := by
  funext i
  have h := r.guard z hz i
  simp only [advance,offer,hz,ite_false]
  split
  · cases hu : e.up <;> simp [hu] at h ⊢ <;> omega
  · rfl

theorem residual (r : e.Ready p cl v) (z : S) (j : e.Aux p cl n) :
    e.auxOut p cl v z j =
      if cl z = e.who then v z j.val else e.exterior p n z := by
  by_cases hz : cl z = e.who
  · have h := inside r hz j.val
    simp only [auxOut,auxIn,offer,hz,ite_true]
    cases hu : e.up <;> simp [hu] at h ⊢ <;> omega
  · have h := r.guard z hz j.val
    simp only [auxOut,auxIn,offer,hz,ite_false]
    cases hu : e.up <;> simp [hu] at h ⊢ <;> omega

end Event
end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms Event.advance_own
#print axioms Event.advance_away
#print axioms Event.residual
