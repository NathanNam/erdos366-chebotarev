import SK226Raw
import SK226Signs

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
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

open Finset

theorem average226 (τ : E₀ →+* ℂ) (T α b : ℝ) [Fintype (P.Assign b)]
    [Fintype (ν[b] → Bool)] (z : ν[b] → ℂ) (hz : ∀ i k, ‖sig z i k‖ = 1) :
    (𝔼 h : ν[b] → Bool, 𝔼 x : P.Assign b, ((Fintype.card D : ℝ) *
        Real.log (Nat.card (P.Assign b)) / 2 +
      b/2 * ∑ i, (P.weight i * Real.exp (-2*α)) *
        ‖(P.rig ι₀ 1 T true b).signal τ (sig (fun j => if h j then -z j else z j)) i x‖^2)) =
      (Fintype.card D : ℝ) * Real.log (Nat.card (P.Assign b)) / 2 +
        b/2 * rate226 P α (τ.comp ι₀) := by
  rw [expect_comm]
  simp_rw [expect_add_distrib,Fintype.expect_const,← mul_expect,expect_sum_comm,← mul_expect,
    signs226 (P.rig ι₀ 1 T true b) τ z hz]
  unfold rate226
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [raw226]

omit [NumberField K] [Fintype X] [Nonempty X] [Fintype J] [Fintype D] in
theorem radii226 (b α : ℝ) (z : Option ν[b] → ℂ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-(0:ℝ))
      (fun l => 0 - b*sensorF210 P b α l))) :
    (∀ i k, ‖sig (fun j => z (some j)) i k‖ = 1) ∧
    ∀ (h : ν[b] → Bool) (i : D) (k : Fin (Nat.card (P.Assign b))),
      ‖if h (.inr (i,k)) then -z (some (.inr (i,k))) else z (some (.inr (i,k)))‖ =
        Real.exp (-b * pen (P.weight i * Real.exp (-2*α)) b k.val) := by
  constructor
  · intro i k
    simp [sig,hz,sensorF210,PowerPrice.extend]
  intro h i k
  split <;> simp [hz,sensorF210,PowerPrice.extend,charges]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.average226
#print axioms Erdos366.Skeleton.Neutral.radii226
