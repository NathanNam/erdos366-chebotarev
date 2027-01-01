import SK347End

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
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 4200000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
local notation "P[" n "," j "," k "]" => Incoming (Supply T n j) (Move E n j) k

def flip357 (n j k : ℕ) (g : Aut E) : Equiv.Perm U[n,j,k] :=
  perm343 T (Equiv.swap (anchor343 T g) g) n j k

def allowed357 (a b : U[n,j,k]) : Prop := ∃ g, flip357 T n j k g a = b

omit [IsGalois ℚ E] in
theorem within357 (a b : U[n,j,k]) (h : allowed357 T a b) :
    let W := fixedBatch T n j
    a.2 = b.2 ∧ W.site a.1 = W.site b.1 ∧ (W.job a.1).h = (W.job b.1).h ∧
      (W.job a.1).l = (W.job b.1).l ∧ (W.job a.1).b = (W.job b.1).b := by
  rcases h with ⟨p,rfl⟩
  intro W
  let e := Equiv.swap (anchor343 T p) p
  have he := job343 T e a.1
  have eh := congrArg Request.h he.symm
  have el := congrArg Request.l he.symm
  have eb := congrArg Request.b he.symm
  exact ⟨rfl,(site343 T e (swap344 T p) a.1).symm,eh,el,eb⟩

omit [IsGalois ℚ E] in
theorem permute357 (a : U[n,j,k]) (X u : ℝ) :
    sorted343 T (fixedBatch T n j) a X g u =
      (fixedBatch T n j).scalar k X (flip357 T n j k g a) g u :=
  recover343 T _ (swap344 T g) a X g (Equiv.swap_apply_left _ _) u


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flip357
#print axioms Erdos366.Skeleton.Neutral.allowed357
#print axioms Erdos366.Skeleton.Neutral.within357
#print axioms Erdos366.Skeleton.Neutral.permute357
