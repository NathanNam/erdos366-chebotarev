import SK357Panel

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

def high366 (a p : Aut E) (up : Bool) : Bool := if p = a then up else !up

def bit366 (a : Aut E) (up : Bool) : ℕ :=
  if high366 a (anchor343 T a) up then 1 else 0

omit [IsGalois ℚ E] in
theorem highLE366 {a d : Aut E} (up : Bool) (hl : T.label a = T.label d)
    (hb : bit366 T a up ≤ bit366 T d up) (p : Aut E) :
    high366 a (anchor343 T p) up = true → high366 d (anchor343 T p) up = true := by
  by_cases hp : T.label p = T.label a
  · have ha := const343 T hp
    have hd := const343 T (hp.trans hl)
    unfold bit366 at hb
    rw [← ha,← hd] at hb
    intro h
    rw [ite_eq_left h] at hb
    by_contra hn
    rw [ite_eq_right hn] at hb
    exact Nat.not_succ_le_zero 0 hb
  · have ha : anchor343 T p ≠ a := fun h =>
      hp ((label343 T p).symm.trans (congrArg T.label h))
    have hd : anchor343 T p ≠ d := fun h =>
      hp (((label343 T p).symm.trans (congrArg T.label h)).trans hl.symm)
    simp only [high366,ite_eq_right ha,ite_eq_right hd,imp_self]

def score366 : L[n,j] → ℕ
  | .inl (.inl _,_) => 0
  | .inl (.inr v,_) => bit366 T v.1 v.2.2.2
  | .inr v => bit366 T v.1 v.2.2.2

def pulse366 (a : L[n,j]) (p : Aut E) : Bool :=
  match a with
  | .inl (.inl _,_) => false
  | .inl (.inr v,_) => high366 v.1 p v.2.2.2
  | .inr v => high366 v.1 p v.2.2.2

omit [IsGalois ℚ E] in
theorem pulseLE366 (e : Equiv.Perm (Aut E)) (he : ∀ a, T.label (e a) = T.label a)
    (a : L[n,j]) (h : score366 T a ≤ score366 T (lower343 T e n j a))
    (p : Aut E) :
    pulse366 T a (anchor343 T p) = true → pulse366 T (lower343 T e n j a) (anchor343 T p) = true := by
  rcases a with (⟨(i|v),b⟩|v)
  · exact fun h => h
  · exact highLE366 T v.2.2.2 (he v.1).symm h p
  · exact highLE366 T v.2.2.2 (he v.1).symm h p

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.high366
#print axioms Erdos366.Skeleton.Neutral.bit366
#print axioms Erdos366.Skeleton.Neutral.highLE366
#print axioms Erdos366.Skeleton.Neutral.score366
#print axioms Erdos366.Skeleton.Neutral.pulse366
#print axioms Erdos366.Skeleton.Neutral.pulseLE366
