import BC78Actual

namespace Erdos366.DoubleGate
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

/-- Outer index is the third input, then the two indices in the child. -/
abbrev Choice := ℕ × (ℕ × ℕ)
abbrev Board (k : ℕ) (E : Type) := (Fin (k+1) × Fin (k+1)) → E

def slots (p : Choice) : Fin 3 → ℕ := ![p.2.1,p.2.2,p.1]

def total (p : Choice) := degree p.2 + p.1

theorem slots_sum : indexSum slots = total := by
  funext p
  simp [slots,indexSum,total,degree,Fin.sum_univ_three,add_assoc]

def square (k : ℕ) := pairs (List.range (k+1)) (List.range (k+1))

def cube (k : ℕ) := pairs (List.range (k+1)) (square k)

def chooseTwo (l : Fin 3 → ℕ) (p : ℕ × ℕ) := decide (p.1 < l 0 ∧ p.2 < l 1)

def keepChild (l : Fin 3 → ℕ) (k j : ℕ) :=
  keepTerms degree (chooseTwo l) j (square k)

def chooseThree (l : Fin 3 → ℕ) (p : Choice) :=
  chooseTwo l p.2 && decide (p.1 < l 2)

theorem all_three {V : Type} (d : Fin 3 → V → ℕ) (v : V) :
    independentChoice d v slots = chooseThree (fun b => d b v) := by
  funext p
  simp [independentChoice,slots,chooseThree,chooseTwo,Fin.forall_fin_succ,Bool.and_assoc]

theorem in_square {k : ℕ} {p : ℕ × ℕ} (h : p ∈ square k) :
    p.1 ≤ k ∧ p.2 ≤ k := by
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp ha),Nat.le_of_lt_succ (List.mem_range.mp hb)⟩

end
end Erdos366.DoubleGate
