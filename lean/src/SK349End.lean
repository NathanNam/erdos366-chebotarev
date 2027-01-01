import SK349Choose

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Interlace Station LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {M j k b : ℕ}


theorem marked349 (hplan : layouts349) : marked319 := by
  intro F _ _ _ hi x y hx _ _ _ _ _ _ _
  have hd : 0 ≤ Dsource := Dsource_eq.symm ▸ Spectral93.dplus_nonneg
  let C := rateWith (Module.finrank ℚ F) (Dsource/6) 5 4
  have hc : 0 ≤ C := by unfold C rateWith Sink.Exterior.charge; positivity
  obtain ⟨j,hj,hround⟩ := cutoff (4*C)
  obtain ⟨m₀,_,hprime⟩ := cutoff (2*C*j)
  obtain ⟨M,hM,hp⟩ := Nat.exists_infinite_primes (max 385 m₀)
  obtain ⟨hm,hM'⟩ := max_le_iff.mp hM
  obtain ⟨K,fK,nK,gK,aK,iK,hi',T,hT⟩ := packetField F hi M hp hm
  let : NeZero M := ⟨hp.ne_zero⟩
  have side := Reflection.from_table T (table_pairs hp (by omega))
  have hnull := (Reflection.null_iff_side T).mpr side
  obtain ⟨b,hb,hstack⟩ := stack_bound K
  let B : ℝ := (6*((5:ℕ):ℝ))*(b*(2*((4:ℕ):ℝ))^2)
  obtain ⟨k,hk,hstep⟩ := cutoff (8*B*j)
  have h := choose349 (x:=incl F K x) (y:=incl F K y) hplan hi' T ((map_ne_zero _).mpr hx.1)
    hT (by exact_mod_cast hm) hnull hj hk hb hstack
    (hround j le_rfl) (hprime M hM') (hstep k le_rfl)
  exact ⟨K,fK,nK,gK,aK,iK,hi',h⟩

theorem upward4Sorted (hc : selected74) (hl : layouts349) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  upward4Packet hc (marked349 hl) ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marked349
#print axioms Erdos366.Skeleton.Neutral.upward4Sorted
