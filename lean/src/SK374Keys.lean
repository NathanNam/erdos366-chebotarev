import SK370End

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

def compact374 (a : Option (Move E n j)) := a.map (phase370 T)
def mark374 (a : Option L[n,j]) := a.map (root370 T)

omit [IsGalois ℚ E] in
theorem compactKey374 (a : Option (Move E n j)) :
    mark374 T (a.map Sum.inr) = (compact374 T a).map Sum.inr := by
  cases a <;> rfl

omit [IsGalois ℚ E] in
theorem disjoint374 (a : Option (Move E n j)) (i : Supply T n j) (s : Bool) :
    mark374 T (a.map Sum.inr) ≠ mark374 T (some (.inl (i,s))) := by
  cases a <;> intro h <;> cases h

omit [IsGalois ℚ E] in
theorem supplyKey374 (i d : Supply T n j) (s t : Bool)
    (he : mark374 T (some (.inl (i,s))) = mark374 T (some (.inl (d,t)))) : s = t := by
  have h : orbitSet367 T (.inl (i,s)) = orbitSet367 T (.inl (d,t)) :=
    Sum.inl.inj (Option.some.inj he)
  have hd := mem367 T (.inl (d,t))
  rw [← h] at hd
  obtain ⟨e,_,heq⟩ := hd
  exact congrArg Prod.snd (Sum.inl.inj heq)

omit [IsGalois ℚ E] in
theorem tag374 (a b : Option (Move E n j)) :
    mark374 T (a.map Sum.inr) = mark374 T (b.map Sum.inr) ↔ compact374 T a = compact374 T b := by
  rw [compactKey374,compactKey374]
  cases a <;> cases b <;> simp [compact374]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.compact374
#print axioms Erdos366.Skeleton.Neutral.mark374
#print axioms Erdos366.Skeleton.Neutral.compactKey374
#print axioms Erdos366.Skeleton.Neutral.disjoint374
#print axioms Erdos366.Skeleton.Neutral.supplyKey374
#print axioms Erdos366.Skeleton.Neutral.tag374
