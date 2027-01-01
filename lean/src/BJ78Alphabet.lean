import BJ78Embed

namespace Erdos366.BinaryGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.RawPacket
variable (F : Type) [Field F] [Fintype F] (n N : ℕ)

/-- Exhibit an integer table for the full alphabet. This is an existence
test for the field statement, with no claim of small arithmetic height. -/
def basis (F : Type) (n : ℕ) (_ : Bool) (w : Letter F n) (x : Letter F n) : ℤ :=
  if x = w then 1 else 0

def evaluateAt (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (Letter F n → ℤ) →+ Letter F n where
  toFun z := ∑ x, z x • x
  map_zero' := by simp
  map_add' z w := by simp [add_smul,Finset.sum_add_distrib]

theorem on_basis (b : Bool) (w : Letter F n) :
    evaluateAt F n (basis F n b w) = w := by
  change ∑ x, basis F n b w x • x = w
  rw [Finset.sum_eq_single w]
  · simp [basis]
  · intro x _ h
    simp [basis,h]
  · simp

theorem alphabet : Codes (k := fun _ : Unit => F)
    (A := fun _ : Bool => Letter F n)
    (basis F n) (fun _ _ => n) (fun _ => evaluateAt F n) := by
  intro b
  have e : evaluateAt F n ∘ basis F n b = id := funext fun x => on_basis F n b x
  rw [e]
  exact Function.bijective_id

def enter (F : Type) [Field F] [Fintype F] (n N : ℕ) :
    (Letter F n → ℤ) →+ Letter F N :=
  (packIn F n N).comp ((Pi.evalAddMonoidHom (fun _ : Unit => Vec n F) ()).comp (evaluateAt F n))

end
end Erdos366.BinaryGate
