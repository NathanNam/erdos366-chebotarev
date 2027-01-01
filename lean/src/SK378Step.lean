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

open Global366.SlotEnergy.Component.Splice Global366.SlotEnergy.Component.Splice.Cross
open Census Masked LiftChain NumberField Finset Interlace
variable {K : Type} [Field K] [NumberField K] {M j : ℕ}
open Net
set_option maxHeartbeats 5800000

def good378 {U : Type} (r : Option U → ℕ) (c : U → ℕ) (k : ℕ) : Prop :=
  ∀ i l, r i ≤ r l → i.elim k c ≤ l.elim k c

theorem next378 {U J : Type} [Fintype J] (r : Option U → ℕ) (up : Bool) (c : U → ℕ) (t k : ℕ)
    (ht : if up then t ≤ k else k ≤ t)
    (htm : good378 r c t) (hkm : good378 r c k) :
    good378 (nextRank (J:=J) r up) (Sum.elim c (fun _ => t)) k := by
  intro a b h
  have hp := Splice.stable r up h
  have h₁ := hkm _ _ hp
  have h₂ := htm _ _ hp
  rcases a with (_|(_|u)) <;> rcases b with (_|(_|v))
  · exact le_rfl
  · exact h₁
  · change k ≤ t
    cases up <;> simp only [nextRank,parent,child,Splice.index,Bool.false_eq_true,ite_false,ite_true] at h ht <;> omega
  · exact h₁
  · exact h₁
  · exact h₂
  · change t ≤ k
    cases up <;> simp only [nextRank,parent,child,Splice.index,Bool.false_eq_true,ite_false,ite_true] at h ht <;> omega
  · exact h₂
  · exact le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.good378
#print axioms Erdos366.Skeleton.Neutral.next378
