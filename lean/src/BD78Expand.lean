import BD78Board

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
variable {E U : Type} [CommRing E] [Field U] {k : ℕ}

def singleTerm (y : Board k E) (x : ℕ → E) (p : Choice) :=
  y (atPair k p.2) * x p.1

def rootR (k : ℕ) (t : E) (y : Board k E) (x : ℕ → E) :=
  collectR k t y * word k t x

theorem second_ring (k : ℕ) (t : E) (y : Board k E) (x : ℕ → E) :
    rootR k t y x = ((cube k).map fun p => t^total p * singleTerm y x p).sum := by
  change ((square k).map fun p => t^degree p * y (atPair k p)).sum * word k t x = _
  rw [cube,pairs_total,word,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [total,singleTerm,pow_add]
  ring

/-- The outer convolution runs over the independent third digit c.
The left input is the child coefficient at k-c. -/
def rootF (k : ℕ) (q : E →+* U) (l : Fin 3 → ℕ) (y : Board k E) (x : ℕ → E) :=
  (((List.range (k+1)).filter fun i => decide (i < l 2)).map
    fun i => collectF k q l (k-i) y * q (x i)).sum

theorem row (l : Fin 3 → ℕ) {i : ℕ} (hi : i ≤ k) :
    keepTerms total (chooseThree l) k ((square k).map fun p => (i,p)) =
      if i < l 2 then (keepChild l k (k-i)).map (fun p => (i,p)) else [] := by
  unfold keepTerms
  rw [List.filter_map]
  by_cases h : i < l 2
  · rw [ite_eq_left h]
    apply congrArg (List.map _)
    apply List.filter_congr
    intro p _
    have e : degree p + i = k ↔ degree p = k-i := by omega
    simp [total,chooseThree,e,h]
  · simp [chooseThree,h]

end
end Erdos366.DoubleGate
