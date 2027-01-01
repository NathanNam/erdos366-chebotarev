import SK370Ranked
import SK368End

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

omit [IsGalois ℚ E] in
theorem combine370 {hk : 0 < k} (he : Even n) (hn : 0 < n) (hX : 192 ≤ X)
    (F : Batch.Layout W[n,j] hk X x y n)
    (h : ∀ a b d : Option U[n,j,k], F.r a < F.r b → F.r b < F.r d →
       key370 T a = key370 T d → key370 T a = key370 T b) :
    ∃ v : U[n,j,k] → U[n,j,k] → ℕ, protects359 T F v ∧ ordered359 T F v := by
  obtain ⟨v,hv⟩ := protective359 T hn F
  let C := first368 F.r (key370 T)
  have hc : ∀ a b, C a = C b ↔ key370 T a = key370 T b :=
    fibres368 F.r (key370 T) F.unique
  refine ⟨v,hv,ranked364 T F v hv C (lineScore367 T) ?_ ?_
    (between368 F.r (key370 T) F.unique h) ?_⟩
  · intro i hi
    have hx : none = some (root370 T i.1) := (hc none (some i)).mp hi
    cases hx
  · intro i l hi
    exact (hc _ _).mpr (group370 T i l hi)
  · intro a d hh hs g u _
    exact ranked370 T he hX a d ((hc _ _).mp hh) hs g u


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.combine370
