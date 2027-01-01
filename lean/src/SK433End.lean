import SK418End
import SK385End
import SK430End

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


open Erdos366.Prices.Cut Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
  {F B : Type} [Field F] [Field B]
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000


variable (κ M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ)
    (T : Fin N → ℝ) (H α ε : ℝ)
    (v : AbsoluteValue B ℝ) (σ : F →+* B) (z : Option ν[b] → B)
local notation "w₀" => grid418 P κ M C R T H b α ε
local notation "φ₀" => ev331 U₀ σ z

def beta433 (κ : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (i : Fin 2) (j : Fin (N+1)) := κ * before385 (targets384 C R T i) j

theorem grid433 (i : Fin 2) (j : Fin (N+1)) :
    w₀ (some (pulse290 P b i j)) = loss395 P H i j / b +
      (κ/b) * targets384 C R T i j := by
  change modeW291 P b true (sensorW210 P H b α ε) (pulse290 P b i j) + _ = _
  rw [pulse395]
  rfl

theorem telescope433 (i : Fin 2) (j : Fin (N+1)) :
    ∑ k ∈ Finset.Iic j, loss395 P H i k = P.score 1 H 0 0 i (j,none) := by
  induction j using Fin.induction with
  | zero =>
    change before385 (loss395 P H i) 0 = _
    rw [first385,loss395,Fin.cases_zero,sub_zero]
  | succ j ht =>
    change before385 (loss395 P H i) j.succ = _
    rw [next385,before385,ht,loss395,Fin.cases_succ,sub_add_cancel]

theorem sum433 (i : Fin 2) (j : Fin (N+1)) :
    ∑ k ∈ Finset.Iic j, -(w₀ (some (pulse290 P b i k))) =
      -(P.score 1 H 0 (beta433 κ C R T) i (j,none) / b) := by
  simp_rw [grid433]
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    telescope433]
  simp [WindowPrice.Mux.score, beta433, before385]
  ring

theorem radius433 (i : Fin 2) {A₁ : Type} [CommRing A₁] (ψ : A₁ →+* B)
    (e : Fin (N+1) → A₁)
    (he : ∀ k, v (ψ (e k)) = Real.exp (-(w₀ (some (pulse290 P b i k)))))
    (j : Fin (N+1)) :
    v (ψ (prod333 e j)) =
    Real.exp (-(P.score 1 H 0 (beta433 κ C R T) i (j,none) / b)) := by
  rw [prod333, map_prod, map_prod, ← sum433 P b κ M C R T H α ε i j, Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ => he k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.beta433
#print axioms Erdos366.Skeleton.Neutral.grid433
#print axioms Erdos366.Skeleton.Neutral.telescope433
#print axioms Erdos366.Skeleton.Neutral.sum433
#print axioms Erdos366.Skeleton.Neutral.radius433
