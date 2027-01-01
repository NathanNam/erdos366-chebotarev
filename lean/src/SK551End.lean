import SK508End
import SK521End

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

omit [IsGalois ℚ K] [Fintype I] in
theorem exact551 (k : I) (i : Fin 2) (j : Fin N) :
    (𝔼 φ : K →+* ℂ, 𝔼 a, drift507 A[k] y i j φ a) =
    spent484 A[k] i j / 2 * (moment508 A[k] i / (y j)^2) - spent484 A[k] i j/2 := by
  have h (φ : K →+* ℂ) : (𝔼 a, drift507 A[k] y i j φ a) =
      𝔼 x, (part506 A[k] y i j (φ ((P.win (i,k)).x x : K)) - spent484 A[k] i j/2) :=
    point487 (P.page (i,k) j) (fun x =>
      part506 A[k] y i j (φ ((P.win (i,k)).x x : K)) - spent484 A[k] i j/2)
  simp only [h,part506,expect_sub_distrib,Fintype.expect_const,← mul_expect,← expect_div]
  all_goals rfl

omit [IsGalois ℚ K] in
theorem pooled551 (i : Fin 2) (j : Fin N) (hy : 1 ≤ y j)
    (hc : ∑ k, spent484 A[k] i j * moment508 A[k] i ≤
      (∑ k, spent484 A[k] i j) * (y j)^2) :
    (∑ k, 𝔼 φ : K →+* ℂ, 𝔼 a, drift507 A[k] y i j φ a) ≤ 0 := by
  simp only [exact551]
  have h := (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hy) 2)).mpr hc
  have e (k : I) : spent484 A[k] i j / 2 * (moment508 A[k] i / (y j)^2) =
      (spent484 A[k] i j * moment508 A[k] i / (y j)^2) / 2 := by ring
  simp only [e, sum_sub_distrib, ← sum_div]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_right h (by norm_num))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact551
#print axioms Erdos366.Skeleton.Neutral.pooled551
