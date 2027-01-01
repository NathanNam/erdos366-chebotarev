import SK370Displaced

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
theorem ranked370 (he : Even n) (hX : 192 ≤ X)
    (a d : U[n,j,k]) (eq : key370 T (some a) = key370 T (some d))
    (hs : lineScore367 T a ≤ lineScore367 T d) (g : Aut E) (u : ℝ) :
    sorted343 T W[n,j] a X g u ≤ sorted343 T W[n,j] d X g u := by
  have h : root370 T a.1 = root370 T d.1 := Option.some.inj eq
  rcases a with ⟨a,t⟩
  rcases d with ⟨d,s⟩
  cases a with
  | inl i =>
    cases d with
    | inl l =>
      have heq : orbitSet367 T (n:=n) (j:=j) (.inl i) = orbitSet367 T (.inl l) := Sum.inl.inj h
      have hd := mem367 T (n:=n) (j:=j) (.inl l)
      rw [← heq] at hd
      obtain ⟨e,hp,ha⟩ := hd
      exact orbit367 T (.inl i,t) (.inl l,s) e hp ha hs hX g u
    | inr w => cases h
  | inr v =>
    cases d with
    | inl i => cases h
    | inr w => exact displaced370 T he hX v w t s (Sum.inr.inj h) hs g u


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ranked370
