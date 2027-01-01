import SK162Transfer
import SK162Normalize
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Exact placewise bound, with no lower bound on p, no restriction on
the prefix or fixed list, and no assumption that the selected place is
in the growing set. The plan only needs correct current bands. -/
theorem oldLocalAt_proved (a : Plan d G) (sys : WindowPrice.System E)
    (l : ℕ) (p : Nat.Primes) (v : PPlace E p.val)
    (hG : 0 < G) (hc : currentBands d a) (hu : v.val.abv (discr E) = 1) :
    oldLocalAt d b a sys l p v :=
  oldLocalAt_of_markerTotal d b a sys l p v (marker_cost d a p v hG hc hu sys b.pr l)

theorem oldLocalGeometry (sys : WindowPrice.System E)
    (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) : oldLocalTail d b sys q := by
  obtain ⟨_,_,_,h⟩ := hg.1
  filter_upwards [h,eventually_gt_atTop 0] with G hG h0
  intro l _ _ p _ _ v hu
  exact oldLocalAt_proved d b (q G) sys l p v h0 hG.1 hu

theorem oldLocalStage : OldLocal d b := by
  exact ⟨0,fun _ _ => ⟨0,fun _ _ _ sys q hc => oldLocalGeometry d b sys q hc.2.1.1⟩⟩

theorem oldLocalStages : EachStage (@OldLocal) := by
  intro K _ _ _ _ a c _ T _ _ m _ _ I J M _ _ _ D _ Z _ u _ st _ k
  exact oldLocalStage D (st k)

/-- The density estimate is still a hypothesis. -/
theorem oldStages_of_density (hd : Erdos366.Skeleton.Prime.Spectral96) : EachStage (@Old) :=
  oldStages_of_local hd oldLocalStages

/-- Replace original input 9 by the previously registered row 49. -/
theorem upwardDensity
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (hd : Erdos366.Skeleton.Prime.Spectral96)
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upwardOld hc hn hr ha hx hd oldLocalStages hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldLocalAt_proved
#print axioms Erdos366.Skeleton.Neutral.oldLocalGeometry
#print axioms Erdos366.Skeleton.Neutral.oldLocalStage
#print axioms Erdos366.Skeleton.Neutral.oldLocalStages
#print axioms Erdos366.Skeleton.Neutral.oldStages_of_density
#print axioms Erdos366.Skeleton.Neutral.upwardDensity
