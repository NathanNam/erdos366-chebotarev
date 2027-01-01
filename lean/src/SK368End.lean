import SK368Convex
import SK367End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {M k j : ℕ} {X : ℝ} (T : Slots E M)
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "L[" n "," j "]" => Lowering (Supply T n j) (Move E n j)
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k

variable {hk : 0 < k}
local notation "F[" n "," j "," h "," X "]" => Batch.Layout (fixedBatch T n j) h X x y n

omit [IsGalois ℚ E] in
theorem contiguous368 (hX : 192 ≤ X) (F : F[n,j,hk,X]) (hn : 0 < n)
    (h : ∀ a b d : Option U[n,j,k], F.r a < F.r b → F.r b < F.r d →
        key367 T a = key367 T d → key367 T a = key367 T b) :
    ∃ v : U[n,j,k] → U[n,j,k] → ℕ, protects359 T F v ∧ ordered359 T F v := by
  obtain ⟨v,hv⟩ := protective359 T hn F
  refine ⟨v,hv,actual367 T hX F v hv (first368 F.r (key367 T))
    (fibres368 F.r (key367 T) F.unique) (between368 F.r (key367 T) F.unique h)⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.contiguous368
