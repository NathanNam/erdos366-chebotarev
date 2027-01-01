import SK579End
import SK553End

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
set_option maxHeartbeats 4100000

local notation "A[" k "]" => sub521 P k


def turn580 (r : Fin 2 → Equiv.Perm I) : Equiv.Perm (Fin 2 × I) where
  toFun z := (z.1, r z.1 z.2)
  invFun z := (z.1, (r z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

variable (p : InfinitePlace K → Fin 2 → Equiv.Perm I)
local notation "L[" v "]" => shuffle565 P (turn580 (p v))
local notation "M[" v "," k "]" => sub521 L[v] k

omit [IsGalois ℚ K] in
theorem pooled580 (i : Fin 2) (hy : ∀ j, 1 ≤ y j)
    (hcap : ∀ j, ∑ k, spent484 A[k] i j * moment508 A[k] i ≤
      (∑ k, spent484 A[k] i j) * (y j)^2) :
    (𝔼 φ : K →+* ℂ, ∑ k, ∑ j, 𝔼 a, drift507 M[InfinitePlace.mk φ,k] y i j φ a) ≤ 0 := by
  have he (φ : K →+* ℂ) :
      (∑ k, ∑ j, 𝔼 a, drift507 M[InfinitePlace.mk φ,k] y i j φ a) =
      ∑ k, ∑ j, 𝔼 a, drift507 A[k] y i j φ a :=
    Fintype.sum_equiv (p (InfinitePlace.mk φ) i) _ _ (fun _ => rfl)
  simp only [he,expect_sum_comm]
  rw [Finset.sum_comm]
  exact sum_nonpos fun j _ => pooled551 P y i j (hy j) (hcap j)

omit [IsGalois ℚ K] in
theorem sum580 (α : ℝ)
    (ha : ∀ v k j, Mux.page L[v] (0,k) j = Mux.page L[v] (1,k) j)
    (b : InfinitePlace K → I → Prop)
    (hc : ∀ (φ : K →+* ℂ) k, b (InfinitePlace.mk φ) k →
      ∀ x, φ ((Mux.win L[InfinitePlace.mk φ] (1,k)).x x : K) =
        conj (φ ((Mux.win L[InfinitePlace.mk φ] (0,k)).x x : K)))
    (hy : ∀ j, 1 ≤ y j)
    (hcap : ∀ i j, ∑ k, spent484 A[k] i j * moment508 A[k] i ≤
      (∑ k, spent484 A[k] i j) * (y j)^2) :
    sum579 P (fun v => turn580 (p v)) α (fun v k => pick506 M[v,k] y (b v k)) +
      (∑ i, P.weight i * lossRate α) ≤
      𝔼 φ : K →+* ℂ, ∑ k, chain507 M[InfinitePlace.mk φ,k] y (b (InfinitePlace.mk φ) k) α := by
  have hw (v : InfinitePlace K) :
      (∑ k, ∑ i, Mux.weight M[v,k] i * lossRate α) = ∑ i, P.weight i * lossRate α := by
    have he : (∑ z, Mux.weight L[v] z * lossRate α) = ∑ i, P.weight i * lossRate α :=
      Fintype.sum_equiv (turn580 (p v)) _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type_right] at he
    exact he
  have h (φ : K →+* ℂ) (k : I) := expect_le_expect (s:=univ) (fun a _ =>
    row507 M[InfinitePlace.mk φ,k] y (b (InfinitePlace.mk φ) k) hy α φ a
      (ha (InfinitePlace.mk φ) k) (hc φ k))
  have ht (i : Fin 2) := pooled580 P y p i hy (hcap i)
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
#print axioms Erdos366.Skeleton.Neutral.turn580
#print axioms Erdos366.Skeleton.Neutral.pooled580
#print axioms Erdos366.Skeleton.Neutral.sum580
