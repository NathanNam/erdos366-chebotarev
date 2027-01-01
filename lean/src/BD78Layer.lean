import BD78Coefficient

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

theorem carry_identity {q : E →+* U} {t : E} (sur : Function.Surjective q)
    (md : ∀ x, q x = 0 ↔ t ∣ x) (last : t^k ≠ 0) (zero : t^(k+1) = 0)
    (l : Fin 3 → ℕ) (y : Board k E) (x : ℕ → E) :
    rootR k t y x - top_digit (truncation q sur md last zero) (rootF k q l y x) =
      ((offTerms total (chooseThree l) k (cube k)).map
       fun p => t ^ total p * singleTerm y x p).sum := by
  rw [second_ring,← second_field,sub_eq_iff_eq_add]
  have h := top_sum (truncation q sur md last zero)
    ((keepTerms total (chooseThree l) k (cube k)).map (singleTerm y x))
  rw [List.map_map,List.map_map] at h
  exact (split_terms zero total (chooseThree l) (cube k) (singleTerm y x)).trans
    (congrArg (fun z => ((offTerms total (chooseThree l) k (cube k)).map
      fun p => t ^ total p * singleTerm y x p).sum + z) h.symm)

end
end Erdos366.DoubleGate
