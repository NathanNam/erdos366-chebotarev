import BK78Code

namespace Erdos366.RecursiveGate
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate
open Erdos366.RawPacket Erdos366.DigitMotion


variable {β : Type} [Fintype β] (F : Type) [Field F] [Fintype F] (m : β → ℕ) (N : ℕ)

/-- An integer coordinate for every possible letter of every leaf.
This example witnesses the field hypotheses alone. -/
abbrev Axis (F : Type) {β : Type} (m : β → ℕ) := Σ b, Letter F (m b)

def unitCode (F : Type) {β : Type} (m : β → ℕ) (b : β)
    (w : Letter F (m b)) (v : Axis F m) : ℤ := if v = ⟨b,w⟩ then 1 else 0

def retrieve (b : β) (z : Axis F m → ℤ) : Letter F (m b) :=
  evaluateAt F (m b) (fun x => z ⟨b,x⟩)

omit [Fintype β] in
theorem retrieve_unit (b : β) (w : Letter F (m b)) :
    retrieve F m b (unitCode F m b w) = w := by
  have e : (fun x => unitCode F m b w ⟨b,x⟩) = basis F (m b) false w := by
    funext x
    simp [unitCode,basis]
  unfold retrieve
  rw [e,on_basis]

omit [Fintype β] in
theorem fullCode : Codes (k := fun _ : Unit => F)
    (A := fun b => Letter F (m b)) (unitCode F m) (fun b _ => m b) (retrieve F m) := by
  intro b
  have e : retrieve F m b ∘ unitCode F m b = id := funext (retrieve_unit F m b)
  rw [e]
  exact Function.bijective_id

def assemble : (Axis F m → ℤ) →+ Letter F N where
  toFun z := ∑ x : Axis F m, z x • packIn F (m x.1) N (x.2 ())
  map_zero' := by simp
  map_add' z w := by simp [add_smul,Finset.sum_add_distrib]

theorem full_pad (u : Ultrafilter α) :
    Packs u (unitCode F m) (retrieve F m) (fun _ => assemble F m N) := by
  filter_upwards with i
  intro b w
  rw [retrieve_unit]
  change (∑ x : Axis F m, unitCode F m b w x • packIn F (m x.1) N (x.2 ())) = _
  rw [Finset.sum_eq_single (⟨b,w⟩ : Axis F m)]
  · simp [unitCode]
  · intro x _ h
    simp [unitCode,h]
  · simp

end
end Erdos366.RecursiveGate
