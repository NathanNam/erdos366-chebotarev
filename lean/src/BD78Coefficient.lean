import BD78Expand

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

theorem second_field (k : ℕ) (q : E →+* U) (l : Fin 3 → ℕ)
    (y : Board k E) (x : ℕ → E) :
    ((keepTerms total (chooseThree l) k (cube k)).map fun p => q (singleTerm y x p)).sum =
      rootF k q l y x := by
  unfold rootF cube
  suffices ∀ L : List ℕ, (∀ i ∈ L, i ≤ k) →
      ((keepTerms total (chooseThree l) k (pairs L (square k))).map
       fun p => q (singleTerm y x p)).sum =
      ((L.filter fun i => decide (i < l 2)).map
       fun i => collectF k q l (k-i) y * q (x i)).sum by
    exact this _ fun _ hi => Nat.le_of_lt_succ (List.mem_range.mp hi)
  intro L
  induction L with
  | nil => simp [pairs,keepTerms]
  | cons i L ih =>
    intro h
    have hl := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have he : keepTerms total (chooseThree l) k (pairs (i::L) (square k)) =
        keepTerms total (chooseThree l) k ((square k).map fun p => (i,p)) ++
        keepTerms total (chooseThree l) k (pairs L (square k)) := List.filter_append ((square k).map fun p => (i,p)) (pairs L (square k))
    rw [he,row l (h _ List.mem_cons_self),List.map_append,List.sum_append,hl]
    by_cases hi : i < l 2
    · simp only [ite_eq_left hi,List.filter_cons,decide_eq_true_eq,List.map_cons,List.sum_cons]
      congr 1
      rw [List.map_map]
      simp only [Function.comp_def,singleTerm,map_mul]
      rw [List.sum_map_mul_right]
      rfl
    · simp [hi]

end
end Erdos366.DoubleGate
