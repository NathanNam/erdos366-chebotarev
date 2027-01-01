import SK301Coords
import SK301Descent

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


/-- One coefficient field can be chosen before the clearing exponent
and before specifying the polynomial corrections on that field. -/
theorem edgeField301 (T b : ℝ) (Z : Finset E₀) :
    ∃ F : IntermediateField K E₀, FiniteDimensional K F ∧ (∀ z ∈ Z, z ∈ F) ∧
      ∃ Y : Trial F ν[b] (P.Assign b),
        extend197 F.val.toRingHom Y = trial298 P T b (some 0) ∧
      ∃ (i : ∀ s, Y.idx s) (hi : ∀ s x, Y.coeff s (i s) x = 1),
        ∀ n : ℕ, 0 < n →
          extend197 F.val.toRingHom (shield297 Y i hi (noise298 P b) n) =
            trial298 P T b (some n) := by
  obtain ⟨F,hF,hZ,Y,hY,i,hi,h⟩ := descent301
    (modeY291 P b true (P.rig ι₀ 1 T true b).trial)
    (fun _ => (⟨0,Nat.card_pos⟩ : Fin (Nat.card (P.Assign b)))) (first298 P T b) Z
  refine ⟨F,hF,hZ,Y,hY,i,hi,fun n hn => ?_⟩
  rw [trial298]
  split
  · omega
  · exact h _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edgeField301
