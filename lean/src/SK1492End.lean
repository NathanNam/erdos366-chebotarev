import SK1492One
import SK1492Frame
import SK1492Apply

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


open Erdos366.Skeleton.ShortRows
open Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal

theorem grouped1492 (p : Plan d G) (hi : Imaginary E)
    {sys : WindowPrice.System E} (hf : frame1492 sys) (hs : currentSeparated d p) :
    groupedAt175 d p sys := by
  obtain ⟨D,Z,v,hw,hc,ht,_⟩ := hf
  exact apply1492 d p D Z v sys hi (one1492 d p hs) (prices1492 D Z v sys hw hc ht)

theorem chosen1492 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hi : Imaginary K) :
    ∃ sys : WindowPrice.System K, paired sys ∧ validPaired sys ∧
    ∀ {x y : K} {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
      (d : Presentation x y P S L n) (q : ∀ G, Plan d G), geometry d q →
      ∀ᶠ G in atTop, groupedAt175 d (q G) sys := by
  obtain ⟨sys,hf,hv⟩ := supply1492 K
  refine ⟨sys,pair1492 hf,hv,?_⟩
  intro x y P S L _ _ _ n d q hg
  filter_upwards [separated d q hg] with G hs
  exact grouped1492 d (q G) hi hf hs

def remaining1492 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ rows : Matrix (Padded d) (Coord n S) (𝓞 E), rowConditions d rows →
    ∀ (xOrd : Padded d ≃ Fin (Fintype.card (Padded d)))
      (yOrd : Coord n S ≃ Fin (Fintype.card (Coord n S)))
      (pr : Finset Nat.Primes) (cap : ℝ), 0 < cap →
    ∃ sys : WindowPrice.System E, frame1492 sys ∧
    ∃ q : ∀ G : ℕ, Plan d G, common d sys pr q ∧
      tests d rows xOrd yOrd sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G))

theorem select1492 (h : remaining1492) : selected74 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD rows hr xo yo pr u hu
  obtain ⟨sys,hf,q,hc,ht⟩ := h K hi x y hxy m hm he I J M D hD rows hr xo yo pr u hu
  refine ⟨sys,pair1492 hf,q,hc,?_,ht⟩
  filter_upwards [separated D q hc.1] with G hs
  exact grouped1492 D (q G) hi hf hs

theorem upward3Frame1492 (hc : remaining1492) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  upward3Compact (select1492 hc) ho scan


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.grouped1492
#print axioms Erdos366.Skeleton.Neutral.chosen1492
#print axioms Erdos366.Skeleton.Neutral.remaining1492
#print axioms Erdos366.Skeleton.Neutral.select1492
#print axioms Erdos366.Skeleton.Neutral.upward3Frame1492
