import SK366End
import SK365End
import SK364Order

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

def lineScore367 (a : U[n,j,k]) : ℕ :=
  pair364 (fun s : U[n,j,k] => Grade.pos s.2) (fun s => score366 T s.1) a

omit [IsGalois ℚ E] in
theorem orbit367 (a d : U[n,j,k]) (e : Equiv.Perm (Aut E))
    (he : ∀ g, T.label (e g) = T.label g) (hd : lower343 T e n j a.1 = d.1)
    (h : lineScore367 T a ≤ lineScore367 T d) (hX : 192 ≤ X) (p : Aut E) (u : ℝ) :
    sorted343 T W[n,j] a X p u ≤ sorted343 T W[n,j] d X p u := by
  have hq := job343 T e a.1
  have hs := site343 T e he a.1
  rw [hd] at hq hs
  have heh := congrArg Request.h hq.symm
  have hel := congrArg Request.l hq.symm
  have heb := congrArg Request.b hq.symm
  refine sorted365 T W[n,j] a d hs.symm heh hel heb hX ?_ p u
  have hh := pairLE364 (fun s : U[n,j,k] => Grade.pos s.2) (fun s => score366 T s.1)
    (i:=a) (j:=d) h
  rcases hh with hl|⟨hl,hb⟩
  · exact Or.inl hl
  · refine Or.inr ⟨hl,?_⟩
    intro g i
    have ha : score366 T a.1 ≤ score366 T (lower343 T e n j a.1) := by rw [hd]; exact hb
    have hf := permLE366 T e he a.1 ha g i
    rw [hd] at hf
    exact hf


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lineScore367
#print axioms Erdos366.Skeleton.Neutral.orbit367
