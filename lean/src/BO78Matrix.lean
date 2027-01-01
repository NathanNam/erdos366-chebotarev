import BO78Family

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Erdos366.AgreeGate
variable {O V β : Type} [CommRing O] {b : ℕ} (A : Sites O V b)
    (M : β → Matrix (Fin b) (Fin b) O) (L : β → Set (Fin b → O))
    {d : β → V → ℕ}

/-- The independent residue labels, computed from the coordinates
of the transformed vector at each place. -/
def digitsAt (d : β → V → ℕ) (l : β) (x : L l) : Batch (localData A) (d l) :=
  fun v => reduceAt (localData A v) (d l v)
    (vector b (A.σ v A.delta) (A.σ v ∘ (M l).mulVec x.val))

/-- The source's alphabet bijection is the only condition here. -/
def Labels (d : β → V → ℕ) := ∀ l, Function.Bijective (digitsAt A M L d l)

def transformed (l : β) (x : L l) : globalRing A :=
  vector b A.delta ((M l).mulVec x.val)

theorem local_eq_global (l : β) (x : L l) :
    digitsAt A M L d l x = reduction A (d l) (transformed A M L l x) := by
  funext v
  rw [reduction_at,transformed,at_vector]
  rfl

def alphabetData (a : Labels A M L d) : AlphabetData (localData A) d where
  letters := fun l => L l
  value l x v := atPlace A v (transformed A M L l x)
  bij l := by
    have eq : (fun x : L l => fun v =>
        reduceAt (localData A v) (d l v) (atPlace A v (transformed A M L l x))) =
        digitsAt A M L d l := (funext (local_eq_global A M L l)).symm
    rw [eq]
    exact a l

theorem leaf_onto (a : Labels A M L d) (l : β) :
    Function.Surjective (reduction A (d l)) := by
  intro y
  obtain ⟨x,rfl⟩ := (a l).2 y
  exact ⟨_, (local_eq_global A M L l x).symm⟩

end
end Erdos366.RingGate
