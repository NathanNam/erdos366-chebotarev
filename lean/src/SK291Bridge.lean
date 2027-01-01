import SK291Trial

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


open Gauss OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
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


variable (b : ℝ) (m : Bool)

omit [NumberField K] [Fintype X] [Nonempty X] [Fintype J] [Fintype D] in
theorem keep291 (w : ν[b] → ℝ) (α ε : ℝ) :
    modeW291 P b m w + (-ε) • sensorF210 P b α =
      modeW291 P b m (w + (-ε) • sensorF210 P b α) := by
  cases m
  · rfl
  · exact shift290 P b w (charges P.weight α b 1) (-ε)

theorem ice291 (Y₁ : Gauss.Trial E₀ (Var (P.Assign b) P.Term) (P.Assign b)) (w : ν[b] → ℝ) :
    (modeY291 P b m Y₁).price (U₀).arena (U₀).cold (modeW291 P b m w) =
      Y₁.price (U₀).arena (U₀).cold w := by
  cases m
  · rfl
  · exact equal290 P b Y₁ (core196 d ι₀ (embedding196 K)).cold_good w

theorem heat291 (Y₁ : Gauss.Trial E₀ (Var (P.Assign b) P.Term) (P.Assign b)) (w : ν[b] → ℝ) {v t} (z : (U₀).Ω v t) :
    (modeY291 P b m Y₁).price (U₀).arena ((U₀).lab z) (modeW291 P b m w) =
      Y₁.price (U₀).arena ((U₀).lab z) w := by
  cases m
  · rfl
  · exact equal290 P b Y₁ ((core196 d ι₀ (embedding196 K)).good z) w

theorem field291 (T : ℝ) (U : Finset E₀) :
    ∃ F : IntermediateField K E₀, FiniteDimensional K F ∧ (∀ z ∈ U, z ∈ F) ∧
      ∃ B : Gauss.Trial F ν[b] (P.Assign b),
        extend197 F.val.toRingHom B =
          modeY291 P b m (P.rig ι₀ 1 T true b).trial :=
  descent210 _ U


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.keep291
#print axioms Erdos366.Skeleton.Neutral.ice291
#print axioms Erdos366.Skeleton.Neutral.heat291
#print axioms Erdos366.Skeleton.Neutral.field291
