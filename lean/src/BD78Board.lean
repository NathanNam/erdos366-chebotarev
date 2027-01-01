import BD78Index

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

def atPair (k : ℕ) (p : ℕ × ℕ) : Fin (k+1) × Fin (k+1) :=
  (⟨min p.1 k,by omega⟩,⟨min p.2 k,by omega⟩)

def outer (k : ℕ) (a b : ℕ → E) : Board k E := fun p => a p.1.val * b p.2.val

theorem entry (a b : ℕ → E) {p : ℕ × ℕ} (hp : p ∈ square k) :
    outer k a b (atPair k p) = a p.1 * b p.2 := by
  obtain ⟨ha,hb⟩ := in_square hp
  simp only [outer,atPair,min_eq_left ha,min_eq_left hb]

def word (k : ℕ) (t : E) (a : ℕ → E) :=
  ((List.range (k+1)).map fun i => t^i * a i).sum

/-- One additive map for the intermediate ring reading. -/
def collectR (k : ℕ) (t : E) : Board k E →+ E where
  toFun y := ((square k).map fun p => t^degree p * y (atPair k p)).sum
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,mul_add,List.sum_map_add]

/-- Each independent child coefficient is another additive map of the same fragment. -/
def collectF (k : ℕ) (q : E →+* U) (l : Fin 3 → ℕ) (j : ℕ) : Board k E →+ U where
  toFun y := ((keepChild l k j).map fun p => q (y (atPair k p))).sum
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,map_add,List.sum_map_add]

theorem first_ring (k : ℕ) (t : E) (a b : ℕ → E) :
    collectR k t (outer k a b) = word k t a * word k t b := by
  change ((square k).map fun p => t^degree p * outer k a b (atPair k p)).sum = _
  have eq := List.map_congr_left (l := square k)
    (f := fun p => t^degree p * outer k a b (atPair k p))
    (g := fun p => t^degree p * (a p.1 * b p.2))
    (fun p hp => by rw [entry a b hp])
  rw [eq,square,pairs_total,word,word,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [degree,pow_add]
  ring

end
end Erdos366.DoubleGate
