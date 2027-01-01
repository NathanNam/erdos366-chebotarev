import SK374Segment
import SK374Keys
import SK371Rank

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
theorem lifted374 (r : Option (Move E n j) → ℕ)
    (h : ∀ i m l, r i ≤ r m → r m ≤ r l →
      compact374 T i = compact374 T l → compact374 T i = compact374 T m)
    (a b d : Option U[n,j,k])
    (hab : flex371 k (grouped373 r (mark374 T)) a < flex371 k (grouped373 r (mark374 T)) b)
    (hbd : flex371 k (grouped373 r (mark374 T)) b < flex371 k (grouped373 r (mark374 T)) d)
    (he : key370 T a = key370 T d) : key370 T a = key370 T b := by
  have ht (w : Option U[n,j,k]) : key370 T w = mark374 T (Grade.root w) := by
    cases w <;> rfl
  rw [ht,ht] at he ⊢
  refine segment374 r (mark374 T) (disjoint374 T) (supplyKey374 T) ?_
    _ _ _ (root371 _ _ _ hab.le) (root371 _ _ _ hbd.le) he
  intro i m l hi hl h₀
  exact (tag374 T i m).mpr (h i m l hi hl ((tag374 T i l).mp h₀))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lifted374
