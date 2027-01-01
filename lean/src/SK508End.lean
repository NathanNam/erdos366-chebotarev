import SK507End
import SK504End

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
variable {K X J : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) N) (d : PairData181)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
open scoped ComplexConjugate
open WindowPrice Finset


variable (y : Fin N → ℝ)
set_option maxHeartbeats 1700000

def moment508 (i : Fin 2) := 𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((P.win i).x x : K)‖^2 + 1)

omit [IsGalois ℚ K] in
theorem drift508 (i : Fin 2) (j : Fin N) (hy : 1 ≤ y j) (hc : moment508 P i ≤ (y j)^2) :
    (𝔼 φ : K →+* ℂ, 𝔼 a, drift507 P y i j φ a) ≤ 0 := by
  have h (φ : K →+* ℂ) : (𝔼 a, drift507 P y i j φ a) =
      𝔼 x, (part506 P y i j (φ ((P.win i).x x : K)) - spent484 P i j/2) :=
    point487 (P.page i j) (fun x => part506 P y i j (φ ((P.win i).x x : K)) - spent484 P i j/2)
  have hd := (div_le_one (pow_pos (zero_lt_one.trans_le hy) 2)).mpr hc
  have hle := mul_le_mul_of_nonneg_left hd (half_pos (paid484 P i j)).le
  rw [mul_one] at hle
  simp only [h,part506,expect_sub_distrib,Fintype.expect_const,← mul_expect,← expect_div]
  exact sub_nonpos.mpr hle

theorem mixed508 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J)
    (hs : ∀ s, P.start s < P.start (partner431 s) + 1) (hd : ∀ s, (P.win s).d = 1)
    (ha : ∀ j, P.page 0 j = P.page 1 j) (b : InfinitePlace K → Prop)
    (hc : ∀ φ : K →+* ℂ, b (InfinitePlace.mk φ) →
      ∀ x, φ ((P.win 1).x x : K) = conj (φ ((P.win 0).x x : K)))
    (hy : ∀ j, 1 ≤ y j) (hcap : ∀ i j, moment508 P i ≤ (y j)^2) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      κ * (𝔼 φ : K →+* ℂ, chain507 P y (b (InfinitePlace.mk φ)) α) := by
  refine (real504 P d Z v₀ V hk α hp hs hd (fun v => pick506 P y (b v))
    (fun v => (valid506 P y (b v) hy).1) (fun v => (valid506 P y (b v) hy).2)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  have h (φ : K →+* ℂ) := expect_le_expect (s:=univ) (fun a _ =>
    row507 P y (b (InfinitePlace.mk φ)) hy α φ a ha (hc φ))
  have hh := expect_le_expect (s:=univ) (fun φ _ => h φ)
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,expect_sum_comm] at hh
  have he (i : Fin 2) : (∑ j, 𝔼 φ, 𝔼 a, drift507 P y i j φ a) ≤ 0 :=
    sum_nonpos fun j _ => drift508 P y i j (hy j) (hcap i j)
  simp only [local504,expect_sub_distrib,expect_sum_comm]
  linarith only [hh,he 0,he 1]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.moment508
#print axioms Erdos366.Skeleton.Neutral.drift508
#print axioms Erdos366.Skeleton.Neutral.mixed508
