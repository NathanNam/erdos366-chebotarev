import SK580End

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


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
variable {K X J I : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) N) (d : PairData181)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
open scoped ComplexConjugate
open WindowPrice Finset


variable (y : I → Fin N → ℝ)
set_option maxHeartbeats 4100000

local notation "A[" k "]" => sub521 P k


variable (p : InfinitePlace K → Fin 2 → Equiv.Perm I)
local notation "L[" v "]" => shuffle565 P (turn580 (p v))
local notation "M[" v "," k "]" => sub521 L[v] k

omit [IsGalois ℚ K] in
theorem pooled605 (i : Fin 2)
    (hp : ∀ v k, y (p v i k) = y k)
    (hcap : ∀ j, ∑ k, spent484 A[k] i j * (moment508 A[k] i / (y k j)^2) ≤
      ∑ k, spent484 A[k] i j) :
    (𝔼 φ : K →+* ℂ, ∑ k, ∑ j, 𝔼 a, drift507 M[InfinitePlace.mk φ,k] (y k) i j φ a) ≤ 0 := by
  have he (φ : K →+* ℂ) :
      (∑ k, ∑ j, 𝔼 a, drift507 M[InfinitePlace.mk φ,k] (y k) i j φ a) =
      ∑ k, ∑ j, 𝔼 a, drift507 A[k] (y k) i j φ a := by
    refine Fintype.sum_equiv (p (InfinitePlace.mk φ) i) _ _ fun k => ?_
    rw [hp]
    rfl
  simp only [he,expect_sum_comm]
  rw [Finset.sum_comm]
  refine sum_nonpos fun j _ => ?_
  simp only [exact551,div_mul_eq_mul_div,sum_sub_distrib,← sum_div]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_right (hcap j) (by norm_num))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pooled605
