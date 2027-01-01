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

def phase370 (v : Move E n j) : ℕ × Fin j × Bool × Prop :=
  (T.label v.1, v.2.2.1, v.2.2.2, ((Clock.all E n j).phase v.1 v.2.2.1.val v.2.2.2).need v.2.1)

def root370 (a : L[n,j]) : Set L[n,j] ⊕ (ℕ × Fin j × Bool × Prop) :=
  match a with
  | .inl d => .inl (orbitSet367 T (.inl d))
  | .inr v => .inr (phase370 T v)

def key370 (a : Option U[n,j,k]) := a.map (fun s => root370 T s.1)

omit [IsGalois ℚ E] in
theorem group370 (a d : U[n,j,k]) (h : allowed357 T a d) :
    key370 T (some a) = key370 T (some d) := by
  obtain ⟨p,rfl⟩ := h
  let e := Equiv.swap (anchor343 T p) p
  apply congrArg some
  change root370 T a.1 = root370 T (lower343 T e n j a.1)
  cases ha : a.1 with
  | inl b =>
    rcases b with ⟨(i|v),s⟩
    · rfl
    · exact congrArg Sum.inl (closed367 T (.inl (.inr v,s)) p)
  | inr v =>
    change Sum.inr (phase370 T v) = (Sum.inr (phase370 T (move343 e n j v)) :
      Set L[n,j] ⊕ (ℕ × Fin j × Bool × Prop))
    have h₀ := swap344 T p v.1
    change T.label (e v.1) = T.label v.1 at h₀
    have he : ((Clock.all E n j).phase v.1 v.2.2.1.val v.2.2.2) =
        ((Clock.all E n j).phase (e v.1) v.2.2.1.val v.2.2.2) := by
      unfold Clock.phase
      rfl
    apply congrArg Sum.inr
    change phase370 T v = phase370 T (e v.1,v.2)
    unfold phase370
    dsimp only
    rw [h₀,he]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phase370
#print axioms Erdos366.Skeleton.Neutral.root370
#print axioms Erdos366.Skeleton.Neutral.key370
#print axioms Erdos366.Skeleton.Neutral.group370
