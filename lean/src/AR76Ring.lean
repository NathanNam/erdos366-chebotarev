import AR76Design

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {ι R : Type} [Ring R] {α : Type} {G : α → Type} [∀ i, Ring (G i)]

def coordinates (e : Vec ι ≃+ R) : Law ι :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => e.symm (e x * e y)) (by
    intro y z
    rw [map_add,mul_add,map_add])) (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change e.symm (e (x+y) * e z) = e.symm (e x * e z) + e.symm (e y * e z)
      rw [map_add,add_mul,map_add])

def reduced (e : Vec ι ≃+ R) (π : ∀ i, R →+* G i) : ∀ i, Vec ι →+ G i :=
  fun i => (π i).toAddMonoidHom.comp e.toAddMonoidHom

theorem ring_rule (e : Vec ι ≃+ R) (π : ∀ i, R →+* G i) :
    Compatible (fun _ : Unit => coordinates e) (reduced e π)
      (fun _ i => (AddMonoidHom.mul : G i →+ G i →+ G i)) := by
  intro _ i a b
  change π i (e a) * π i (e b) = π i (e (e.symm (e a * e b)))
  rw [AddEquiv.apply_symm_apply,map_mul]

end
end Erdos366.QuotientTerm
