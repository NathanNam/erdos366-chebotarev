import SK376Stable
import SK375Layout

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


open Global366.SlotEnergy.Component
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
open Census Interlace LiftChain

open Global366.SlotEnergy.Component.Splice Global366.SlotEnergy.Component.Splice.Cross
open NumberField Finset

variable (B : Axis T → Net.System E n)
omit [IsGalois ℚ E] in
theorem orderedFit376 (D : Masked.Fit T B j) (s : Option (Move E n j) → ℕ)
    (hs : ∀ a b, s a = s b ↔ compact374 T a = compact374 T b)
    (ho : ∀ q i l, (B q).r i ≤ (B q).r l → s (i.map (D.e q)) ≤ s (l.map (D.e q))) :
    ∃ D' : Masked.Fit T B j, consecutive375 T D'.r ∧ D'.a = D.a ∧ D'.e = D.e := by
  let D' : Masked.Fit T B j := { D with
    r := pair364 s D.r
    unique := stable376 s D.r D.unique
    ranks := fun q => restrict376 s D.r (B q).r (fun i => i.map (D.e q)) (D.ranks q) (ho q) }
  exact ⟨D', interval376 s D.r (compact374 T) hs, rfl, rfl⟩

omit [IsGalois ℚ E] in
theorem fit376 (I : ∀ q, Index T q (B q) j) (hj : 0 < j)
    (h : ∀ q, Function.Injective (B q).r) (s : Option (Move E n j) → ℕ)
    (hs : ∀ a b, s a = s b ↔ compact374 T a = compact374 T b)
    (ho : ∀ q i l, (B q).r i ≤ (B q).r l → s (i.map (I q).col) ≤ s (l.map (I q).col)) :
    ∃ D : Masked.Fit T B j, consecutive375 T D.r := by
  have hd : ∀ q p, q ≠ p → ∀ i a, (I q).col i ≠ (I p).col a := by
    intro q p hqp i a he
    apply hqp
    rw [← (I q).col_axis i,he,(I p).col_axis]
  obtain ⟨r,hr,ht⟩ := Join.glueRanks (fun q => (I q).col) (fun q => (B q).r) h hd
  let D : Masked.Fit T B j := ⟨gather T B I,fun q => (I q).col,r,hr,ht,
    fun g u => (I (axis T g)).sourceSupport hj g u rfl,
    fun g u => (I (axis T g)).targetSupport hj g u rfl⟩
  obtain ⟨D',hD',_⟩ := orderedFit376 T B D s hs ho
  exact ⟨D',hD'⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orderedFit376
#print axioms Erdos366.Skeleton.Neutral.fit376
