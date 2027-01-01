import SK604End
import SK605End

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
theorem sum606 (α : ℝ)
    (ha : ∀ v k j, Mux.page L[v] (0,k) j = Mux.page L[v] (1,k) j)
    (hc : ∀ (φ : K →+* ℂ) k x, φ ((Mux.win L[InfinitePlace.mk φ] (1,k)).x x : K) =
        conj (φ ((Mux.win L[InfinitePlace.mk φ] (0,k)).x x : K)))
    (hy : ∀ k j, 1 ≤ y k j)
    (hp : ∀ v i k, y (p v i k) = y k)
    (hr : ∀ v k j, 4*spent484 M[v,k] 0 j*spent484 M[v,k] 1 j ≤
      3*(spent484 M[v,k] 0 j+spent484 M[v,k] 1 j)*gap602 M[v,k] j*y k j)
    (hcap : ∀ i j, ∑ k, spent484 A[k] i j * (moment508 A[k] i / (y k j)^2) ≤
      ∑ k, spent484 A[k] i j) :
    sum579 P (fun v => turn580 (p v)) α (fun v k => frame602 M[v,k] (y k)) +
      (∑ i, P.weight i * lossRate α) ≤
      𝔼 φ : K →+* ℂ, ∑ k, chain507 M[InfinitePlace.mk φ,k] (y k) True α := by
  have hw (v : InfinitePlace K) :
      (∑ k, ∑ i, Mux.weight M[v,k] i * lossRate α) = ∑ i, P.weight i * lossRate α := by
    have he : (∑ z, Mux.weight L[v] z * lossRate α) = ∑ i, P.weight i * lossRate α :=
      Fintype.sum_equiv (turn580 (p v)) _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type_right] at he
    exact he
  have h (φ : K →+* ℂ) (k : I) := expect_le_expect (s:=univ) (fun a _ =>
    row604 M[InfinitePlace.mk φ,k] (y k) (hy k) (hr _ k) α φ a
      (ha (InfinitePlace.mk φ) k) (hc φ k))
  have ht (i : Fin 2) := pooled605 P y p i (fun v k => hp v i k) (hcap i)
  have hf (φ : K →+* ℂ) := sum_le_sum (s:=univ) fun k _ => h φ k
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    expect_sum_comm,sum_add_distrib,sum_sub_distrib,hw] at hf
  have hh := expect_le_expect (s:=univ) fun φ _ => hf φ
  have h₀ := ht 0
  have h₁ := ht 1
  simp only [sum579,local504,expect_add_distrib,expect_sub_distrib,
    Fintype.expect_const,expect_sum_comm,sum_sub_distrib] at h₀ h₁ hh ⊢
  linarith only [hh,h₀,h₁]



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sum606
