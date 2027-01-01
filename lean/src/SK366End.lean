import SK366Value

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
theorem requestLE366 (a d : L[n,j])
    (hh : ((W[n,j]).job a).h = ((W[n,j]).job d).h)
    (hl : ((W[n,j]).job a).l = ((W[n,j]).job d).l)
    (p : Aut E) (h : pulse366 T a p = true → pulse366 T d p = true) (i : Port) :
    ((W[n,j]).job a).y i p ≤ ((W[n,j]).job d).y i p := by
  rw [signal366,signal366,hh,hl]
  by_cases ha : pulse366 T a p = true
  · rw [ite_eq_left ha,ite_eq_left (h ha)]
  · rw [ite_eq_right ha]
    split
    · exact ((W[n,j]).job d).ordered i
    · exact le_rfl

omit [IsGalois ℚ E] in
theorem permLE366 (e : Equiv.Perm (Aut E)) (he : ∀ a, T.label (e a) = T.label a)
    (a : L[n,j]) (h : score366 T a ≤ score366 T (lower343 T e n j a)) (g : Aut E) (i : Port) :
    ((W[n,j]).job a).y i (anchor343 T g) ≤
      ((W[n,j]).job (lower343 T e n j a)).y i (anchor343 T g) := by
  have hq := job343 T e a
  have hh := congrArg Request.h hq.symm
  have hl := congrArg Request.l hq.symm
  exact requestLE366 T a (lower343 T e n j a) hh hl
    (anchor343 T g) (pulseLE366 T e he a h g) i


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.requestLE366
#print axioms Erdos366.Skeleton.Neutral.permLE366
