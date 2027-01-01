import SK366Bits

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
theorem signal366 (a : L[n,j]) (p : Aut E) (i : Port) :
    ((W[n,j]).job a).y i p =
      if pulse366 T a p then ((W[n,j]).job a).h i else ((W[n,j]).job a).l i := by
  have hs {Z : ℕ} (R : Ask E Z) (b : Bool) :
      (R.surplus b).y i p =
        if R.high p then (R.surplus b).h i else (R.surplus b).l i := by
    cases b
    · change Z = if R.high p then Z else Z
      exact (ite_self _).symm
    · rfl
  have ho (v : Move E n j) (b : Bool) :
      (offer (Clock.all E n j) (dyad_bounds (2*n)).2.1 v b).high p =
        high366 v.1 p v.2.2.2 := by
    have hu : ((Clock.all E n j).phase v.1 v.2.2.1.val v.2.2.2).up = v.2.2.2 := by
      unfold Clock.phase
      cases h : v.2.2.2 <;> rfl
    let m := ((Clock.all E n j).phase v.1 v.2.2.1.val v.2.2.2).up
    change (if p = v.1 then m else !m) = _
    unfold m
    rw [hu]
    rfl
  rcases a with (⟨(s|v),b⟩|v)
  · exact hs (initial E (dyad_bounds (2*n)).2.1) b
  · let R := offer (Clock.all E n j) (dyad_bounds (2*n)).2.1 v true
    change (R.surplus b).y i p = if high366 v.1 p v.2.2.2 then
      (R.surplus b).h i else (R.surplus b).l i
    rw [← ho v true]
    exact hs R b
  · let R := offer (Clock.all E n j) (dyad_bounds (2*n)).2.1 v false
    change R.goal i p = if high366 v.1 p v.2.2.2 then R.H i else R.L i
    rw [← ho v false]
    rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signal366
