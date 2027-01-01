import SK380Index
import SK379End
import SK377End
import SK375End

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

open Erdos366.Skeleton.ShortRows Global366.RealLocal Read366

theorem compact380 : compactOrder375 := by
  intro F _ _ _ _ x y hy m T _ _ j hj N
  obtain ⟨p,hN,hp,he,hm⟩ := grid379 j N hj
  obtain ⟨d₀,hs,ho⟩ := ordered379 T hj hm
  let σ : F →+* ℂ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨C,hC⟩ := mark377 T x y hy σ d₀ he hp hj (score379 T)
    (key379 T hm) (fun c d _ q =>
      index380 T q x y c d d₀ hj he (tag379 T p) (score379 T) (used379 T q hj) hs ho)
  exact ⟨p,hN,hp,he,C,(Eventually.of_forall hC).frequently⟩

theorem marked380 : marked319 := marked349 (layouts360 (priority370 (intervals375 compact380)))

theorem comparison380 (hc : selected74) (ho : EachStage (@Old)) : Comparison200 :=
  comparison319 hc marked380 ho

theorem upward3Compact (hc : selected74) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  upward4CompactOrder hc compact380 ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.compact380
#print axioms Erdos366.Skeleton.Neutral.marked380
#print axioms Erdos366.Skeleton.Neutral.comparison380
#print axioms Erdos366.Skeleton.Neutral.upward3Compact
