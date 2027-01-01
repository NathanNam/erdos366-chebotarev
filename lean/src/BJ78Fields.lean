import BE78Joint
import BE78List

namespace Erdos366.BinaryGate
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
open Erdos366.ForestGate
variable {V α δ : Type} {K : V → ℕ} {E : V → α → Type} [∀ v i, Field (E v i)]
    {G R : α → Type} [∀ i, CommRing (R i)] [∀ i, Ring (G i)]

/-- All requests at v use a single block of K v coordinates. -/
abbrev Blocks (K : V → ℕ) (E : V → α → Type) (i : α) :=
  ∀ v, Fin (K v) → E v i

def getCoeff (K : V → ℕ) (E : V → α → Type) [∀ v i, Field (E v i)]
    (v : V) (j : ℕ) (i : α) : Blocks K E i →+ E v i where
  toFun x := if hj : j < K v then x v ⟨j,hj⟩ else 0
  map_zero' := by split <;> rfl
  map_add' x y := by split <;> simp

def coeffProduct (K : V → ℕ) (E : V → α → Type) [∀ v i, Field (E v i)]
    (i : α) : Blocks K E i →+ Blocks K E i →+ Blocks K E i where
  toFun x := {
    toFun := fun y v n => convolve n.val (fun j => getCoeff K E v j i x)
      (fun j => getCoeff K E v j i y)
    map_zero' := by funext v n; simp [convolve]
    map_add' := by
      intro y z
      funext v n
      simp only [convolve,map_add,mul_add,List.sum_map_add,Pi.add_apply] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    funext v n
    simp [convolve]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    funext v n
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.add_apply,Pi.add_apply,
      convolve,map_add,add_mul,List.sum_map_add]

theorem coefficient_law (v : V) (j : ℕ) (hj : j < K v) (i : α) (x y : Blocks K E i) :
    getCoeff K E v j i (coeffProduct K E i x y) =
      convolve j (fun n => getCoeff K E v n i x) (fun n => getCoeff K E v n i y) := by
  change (if h : j < K v then coeffProduct K E i x y v ⟨j,h⟩ else 0) = _
  rw [dite_eq_left hj]
  rfl

end
end Erdos366.BinaryGate
