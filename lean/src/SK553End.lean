import SK551End
import SK549End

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


variable (y : Fin N → ℝ)
set_option maxHeartbeats 1700000

local notation "A[" k "]" => sub521 P k

omit [IsGalois ℚ K] in
theorem sum553 (α : ℝ)
    (ha : ∀ k j, P.page (0,k) j = P.page (1,k) j)
    (b : InfinitePlace K → I → Prop)
    (hc : ∀ (φ : K →+* ℂ) k, b (InfinitePlace.mk φ) k →
      ∀ x, φ ((P.win (1,k)).x x : K) = conj (φ ((P.win (0,k)).x x : K)))
    (hy : ∀ j, 1 ≤ y j)
    (hcap : ∀ i j, ∑ k, spent484 A[k] i j * moment508 A[k] i ≤
      (∑ k, spent484 A[k] i j) * (y j)^2) :
    sum549 P α (fun v k => pick506 A[k] y (b v k)) +
      (∑ i, P.weight i * lossRate α) ≤
      𝔼 φ : K →+* ℂ, ∑ k, chain507 A[k] y (b (InfinitePlace.mk φ) k) α := by
  have he (i : Fin 2) : (∑ k, ∑ j, 𝔼 φ, 𝔼 a, drift507 A[k] y i j φ a) ≤ 0 := by
    rw [Finset.sum_comm]
    exact sum_nonpos fun j _ => pooled551 P y i j (hy j) (hcap i j)
  have h (k : I) (φ : K →+* ℂ) := expect_le_expect (s:=univ) (fun a _ =>
    row507 A[k] y (b (InfinitePlace.mk φ) k) hy α φ a (ha k) (hc φ k))
  have hh := sum_le_sum (s:=univ) fun k _ => expect_le_expect (s:=univ) (fun φ _ => h k φ)
  have hw : (∑ i, P.weight i * lossRate α) =
      ∑ k, ∑ i, (Mux.weight A[k] i) * lossRate α := by
    rw [Fintype.sum_prod_type_right]
    rfl
  rw [hw]
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,expect_sum_comm,
    sum_add_distrib,sum_sub_distrib] at hh
  simp only [sum549,local504,expect_sub_distrib,expect_sum_comm,sum_sub_distrib]
  linarith only [hh,he 0,he 1]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sum553
