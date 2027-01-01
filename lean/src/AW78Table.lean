import AV76Tree


namespace Erdos366.RawPacket
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {β ι δ : Type} {A : β → Type} {t : Tree β δ}

def ports (g : ∀ i, A i → Vec ι) (n : β) (x : ∀ i, A i) := g n (x n)

def background [Finite β] (A : β → Type) (tag : β → Sector) : Env (∀ i, A i) :=
  Env.pi (fun i => Env.atom (tag i) (A i))

theorem port_typed [Finite β] (tag : β → Sector) (g : ∀ i, A i → Vec ι) (n : β) :
    (background A tag).Typed (tag n) (ports g n) := by
  intro x y h
  exact congrArg (g n) (h n le_rfl)

/-- A specified coordinate occurs somewhere in the expression. -/
def occurs (i : β) : Tree β δ → Prop
  | .leaf _ n => n = i
  | .node _ _ l r => occurs i l ∨ occurs i r

theorem read_leaf {i : β} (h : occurs i t) {P : β → Prop}
    (a : Leaves (fun _ n => P n) t) : P i := by
  induction t with
  | leaf _ n => exact (show n = i from h) ▸ (show P n from a)
  | node _ _ _ _ l r => exact Or.elim h (fun e => l e a.1) (fun e => r e a.2)

theorem whole_table (all : ∀ i, occurs i t) (g : ∀ i, A i → Vec ι)
    (hg : ∀ i, Function.Injective (g i)) : Determines (ports g) t := by
  intro x y e
  funext i
  exact hg i (read_leaf (all i) (P := fun n => g n (x n) = g n (y n)) e)

theorem port_card [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)]
    (g : ∀ i, A i → Vec ι) (i : β) (h : Function.Injective (g i)) :
    (Set.range (ports g i)).ncard = Fintype.card (A i) := by
  have hr : Set.range (ports g i) = Set.range (g i) := by
    ext v
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y i,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (Function.surjective_eval (β := A) i) x
      exact ⟨y,rfl⟩
  rw [hr, Set.ncard_range_of_injective h, Nat.card_eq_fintype_card]

end
end Erdos366.RawPacket
