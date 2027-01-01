import SK580End
import SK554End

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


variable (p : InfinitePlace K → Fin 2 → Equiv.Perm I)
local notation "L[" v "]" => shuffle565 P (turn580 (p v))
local notation "M[" v "," k "]" => sub521 L[v] k

theorem mixed583 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (hp : ∀ v s, (Mux.win L[v] (partner536 s)).cut.I ≤ (Mux.win L[v] s).cut.J)
    (hs : ∀ v s, Mux.start L[v] s < Mux.start L[v] (partner536 s) + 1) (hd : ∀ s, (P.win s).d = 1)
    (ha : ∀ v k j, Mux.page L[v] (0,k) j = Mux.page L[v] (1,k) j)
    (b : InfinitePlace K → I → Prop)
    (hc : ∀ (φ : K →+* ℂ) k, b (InfinitePlace.mk φ) k →
      ∀ x, φ ((Mux.win L[InfinitePlace.mk φ] (1,k)).x x : K) = conj (φ ((Mux.win L[InfinitePlace.mk φ] (0,k)).x x : K)))
    (hy : ∀ j, 1 ≤ y j)
    (hcap : ∀ i j, ∑ k, spent484 A[k] i j * moment508 A[k] i ≤
      (∑ k, spent484 A[k] i j) * (y j)^2)
    (a : I) (ht : ∀ v k, (pick506 M[v,k] y (b v k)).2 = (pick506 M[v,a] y (b v a)).2) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      κ * (𝔼 φ : K →+* ℂ, ∑ k, chain507 M[InfinitePlace.mk φ,k] y (b (InfinitePlace.mk φ) k) α) := by
  have h := real579 P d (fun v => turn580 (p v)) Z v₀ V hk α hp hs hd
    (fun v k => (pick506 M[v,k] y (b v k)).1)
    (fun v => (pick506 M[v,a] y (b v a)).2)
    (fun v k => (valid506 M[v,k] y (b v k) hy).1)
    (fun v => (valid506 M[v,a] y (b v a) hy).2)
  have he : (fun (v : InfinitePlace K) k =>
      ((pick506 M[v,k] y (b v k)).1,(pick506 M[v,a] y (b v a)).2)) =
      fun v k => pick506 M[v,k] y (b v k) := by
    funext v k
    exact Prod.ext rfl (ht v k).symm
  rw [he,← mul_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum580 P y p α ha b hc hy hcap) hk.le)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixed583
