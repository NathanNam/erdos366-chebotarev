import SK227Denom
import SK226Raw

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
open Finset
set_option maxHeartbeats 6200000

omit [NumberField K] [Fintype D] in
/-- One independent noise input per slot, including the terminal
slot. The partition always contains its designated cut. -/
theorem noise227 (τ : K →+* ℂ) (i : D) :
    ((N:ℝ)+1) * ‖τ (P.win i).d‖^2 ≤ power226 P τ i := by
  let a : P.Piece i := ⟨(P.win i).cut.J,(P.win i).cut.mem_parts⟩
  rw [power226,Fintype.sum_prod_type]
  calc
    _ = ∑ _j : Fin (N+1), ‖τ (P.win i).d‖^2 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      rw [Fintype.sum_option]
      apply le_add_of_nonneg_of_le (expect_nonneg fun _ _ => sq_nonneg _)
      exact single_le_sum (f := fun _k : P.Piece i => ‖τ (P.win i).d‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ a)

omit [Fintype D] in
theorem energyFloor227 (i : D) :
    (N:ℝ)+1 ≤ 𝔼 τ : K →+* ℂ, power226 P τ i := by
  refine le_trans (le_mul_of_one_le_right (by positivity)
    (denom227 (P.win i).d (P.win i).ne)) ?_
  rw [mul_expect]
  exact expect_le_expect fun τ _ => noise227 P τ i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noise227
#print axioms Erdos366.Skeleton.Neutral.energyFloor227
