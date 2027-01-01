import AW78Term


namespace Erdos366.DigitMotion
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
open Erdos366.RawPacket

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D} {e : ∀ i, Q i ≃ P i}

/-- Reproduce a path in the new coordinates, matching every attached seed.
The final projection commutes with the change on the original letters. -/
theorem replay_path (a : Γ.Iso Δ e) {j : ∀ i, D i → P i} {b : Asymptotic u}
    (p : FreePath Γ Ξ j b) :
    ∃ (E : α → Type) (_ : ∀ i, Finite (E i)) (_ : ∀ i, Nonempty (E i))
      (Λ : Ctx T E) (l : ∀ i, E i → Q i) (w : ∀ i, E i ≃ D i),
      FreePath Δ Λ l b ∧ Ξ.Iso Λ w ∧ ∀ i x, e i (l i x) = j i (w i x) := by
  induction p with
  | start => exact ⟨_,_,_,Δ,fun _ => id,e,.start,a,fun _ _ => rfl⟩
  | @push D G _ _ _ _ Ξ j b S x p h ih =>
    obtain ⟨E,_,_,Λ,l,w,f,v,r⟩ := ih
    exact ⟨_,_,_,_,_,_,.push f (h.ext v.ext),v.att S x,fun i y => r i y.1⟩

end
end Erdos366.DigitMotion
