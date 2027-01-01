import SK538End
import SK439End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open WindowPrice
variable {K X J I F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype X] [Nonempty X] {A : Env X} [Fintype J] [Fintype I] {N : ℕ}
    (P : Mux K A J (Fin 2 × I) N)
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
    (κ M : ℝ) (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ)
    (T : Fin N → ℝ)
set_option maxHeartbeats 19000000
set_option maxRecDepth 22000
local notation "L₀" => Z.coldLab v
local notation "β₀" => beta538 κ C R T

local notation "A[" k "]" => sub521 P k

def charge543 (i : Fin 2 × I) :=
  P.weight i * C i -
    (∑ j : Fin (N+1), P.weight i * Sensor.prob (P.base i) j * Real.log (R i j)) +
    (∑ j : Fin N, P.weight i * Sensor.ratio (P.base i) ^ j.succ.val * Real.log (T j))

omit [Fintype X] [Nonempty X] [Fintype J] in
theorem total543 (hR : ∀ i j, 0 < R i j) (hT : ∀ j, 0 < T j) :
    P.correction v 0 β₀ = κ * ∑ i, charge543 P C R T i := by
  rw [Mux.correction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := price385 P 1 C R T i (hR i) hT
  dsimp only at he
  simp only [path385] at he
  unfold charge543
  rw [← he]
  simp only [Win.slope, zero_mul, add_zero,beta538]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring


omit [NumberField K] [Fintype X] [Nonempty X] [Fintype J] in
theorem split543 : (∑ i, charge543 P C R T i) =
    ∑ k, ∑ s, charge439 A[k] (fun i => C (i,k)) (fun i => R (i,k)) T s := by
  rw [Fintype.sum_prod_type_right]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charge543
#print axioms Erdos366.Skeleton.Neutral.total543
#print axioms Erdos366.Skeleton.Neutral.split543
