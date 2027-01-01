import SK149Stages

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/-- Take the G limit for one k at a time. No diagonal choice of G(k). -/
theorem everyGraph
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hd : EachStage (@determinantSum))
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange)) (hb : EachStage (@Cold))
    (hz : EachStage (@ZeroChange)) (ho : EachStage (@Old))
    (hp : EachStage (@Price)) (hf : EachStage (@Fee))
    : EachStage (@graphRR) := by
  intro K _ _ _ hi a c hnrat F hw hs m hm he I J M _ _ _ D hD Z hZ u hu s h k
  apply graphRows D (s k) hc hn hr hi hnrat hm he hD
    (h.admissible D F Z u s hw hs hZ k)
    (hd K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
  exact sameTail D (s k)
    (ha K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (hx K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (hb K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (hz K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (ho K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (hp K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (hf K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)

end
end Erdos366.Skeleton.Neutral
