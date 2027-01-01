import SK210Trial
import OAI.NumberTheory.Beal.WindowProtocol.RMS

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

/-- Sum of the squared input coefficients before shifting the cold price.
The expression lives over the base field and has no seed scale. -/
def power226 (τ : K →+* ℂ) (i : D) : ℝ :=
  ∑ t : P.Term i, match t.2 with
  | none => 𝔼 x : J → X, ‖τ (P.carrier true i t.1 x)‖^2
  | some _ => ‖τ (P.win i).d‖^2

def rate226 (α : ℝ) (τ : K →+* ℂ) :=
  ∑ i, P.weight i * Real.exp (-2*α) * power226 P τ i

theorem split226 {V W Z : Type} [Fintype V] [Fintype W] [Fintype Z] [Nonempty Z]
    (e : V ≃ W × Z) (f : W → ℝ) :
    (𝔼 a, f (e a).1) = 𝔼 a, f a := by
  refine (Fintype.expect_equiv e _ (fun v => f v.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp

theorem raw226 (τ : E₀ →+* ℂ) (i : D) (b T : ℝ) [Fintype (P.Assign b)] :
    (𝔼 x : P.Assign b, ∑ t : P.Term i,
      ‖τ ((P.rig ι₀ 1 T true b).coeff i t x)‖^2) = power226 P (τ.comp ι₀) i := by
  rw [expect_sum_comm,power226]
  apply sum_congr rfl
  rintro ⟨j,_|a⟩ _
  · let Y := P.Noise → Seed b
    let : Fintype Y := Fintype.ofFinite _
    let e : P.Assign b ≃ (J → X) × Y := Equiv.refl _
    exact split226 e (fun v => ‖(τ.comp ι₀) (P.carrier true i j v)‖^2)
  · change (𝔼 x : P.Assign b, ‖τ (P.coefficient ι₀ true b i (j,some a) x)‖^2) =
      ‖(τ.comp ι₀) (P.win i).d‖^2
    simp [WindowPrice.Mux.coefficient]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.power226
#print axioms Erdos366.Skeleton.Neutral.rate226
#print axioms Erdos366.Skeleton.Neutral.split226
#print axioms Erdos366.Skeleton.Neutral.raw226
