import SK175Law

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open Erdos366.Skeleton.ShortRows
open Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal

/-- Alternative, stronger producer. Require the fee law on the very
same sequence chosen for every subsequent test. -/
def selected74 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ rows : Matrix (Padded d) (Coord n S) (𝓞 E), rowConditions d rows →
    ∀ (xOrd : Padded d ≃ Fin (Fintype.card (Padded d)))
      (yOrd : Coord n S ≃ Fin (Fintype.card (Coord n S)))
      (pr : Finset Nat.Primes) (cap : ℝ), 0 < cap →
    ∃ sys : WindowPrice.System E, paired sys ∧
    ∃ q : ∀ G : ℕ, Plan d G, common d sys pr q ∧
      (∀ᶠ g : ℕ in atTop, groupedAt175 d (q g) sys) ∧
      tests d rows xOrd yOrd sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G))

/-- Alternative, weaker consumer. Retain every uniform quantifier. -/
def selected88 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      (∀ᶠ g : ℕ in atTop, groupedAt175 d (q g) sys) → neutralAt d b t U sys q

theorem forgetSelection (hc : selected74) : calibration74 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD rows hr xo yo pr u hu
  obtain ⟨sys,hp,q,hc',_,ht⟩ := hc K hi x y hxy m hm he I J M D hD rows hr xo yo pr u hu
  exact ⟨sys,hp,q,hc',ht⟩

theorem restrictConsumer (hn : neutral88) : selected88 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD b hb
  filter_upwards [hn K hi x y hxy m hm he I J M D hD b hb] with z hz
  intro t ht
  filter_upwards [hz t ht] with u hu
  exact fun h sys q hs _ => hu h sys q hs

theorem selectedGraph (b : Stage d) (hc : selected74) (hn : selected88)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b)
    (hdet : determinantSum d b) (hplan : rowBounds d b) : graphRR d b := by
  apply graphRowsSelected d b hb.2.2.2.2.2 hdet
  obtain ⟨D₀,h⟩ := hplan
  have hh := hn E hi x y hxy n hn0 he P S L d hd b hb
  obtain ⟨D,hD,huse⟩ := ((eventually_gt_atTop (max 0 D₀)).and hh).exists
  obtain ⟨t,ht⟩ := gapChoice d b D
  have g (z : ℝ) (hz : z ≤ D) : gaps d b z t :=
    fun i w hw => ⟨hz.trans_lt (ht i w hw).1, (ht i w hw).2⟩
  have hg := g 0 ((le_max_left _ _).trans hD.le)
  obtain ⟨U₀,tail⟩ := h t (g _ ((le_max_right _ _).trans hD.le))
  obtain ⟨U,hu,hcap,hq⟩ :=
    ((eventually_gt_atTop U₀).and ((capChoice d b t).and (huse t ht))).exists
  obtain ⟨sys,hp,q,hcommon,hpf,htests⟩ :=
    hc E hi x y hxy n hn0 he P S L d hd b.rows hb.2.2.2.1.2.2
      b.xOrd b.yOrd b.pr U hcap.1
  have hcal : calibrated d b U sys q := ⟨hp,hcommon,htests⟩
  exact ⟨t,U,sys,q,hg,hcap,hcal,hq hcap sys q hcal hpf,
    bothDepths89 d b t U hb hg hcap sys q hcal,tail U hu hcap sys q hcal⟩

theorem selectedStages (hc : selected74) (hn : selected88)
    (hx : EachStage (@Exchange)) (ho : EachStage (@Old)) : EachStage (@graphRR) := by
  intro K _ _ _ hi a c hnrat F hw hs m hm he I J M _ _ _ D hD Z hZ u hu s h k
  apply selectedGraph D (s k) hc hn hi hnrat hm he hD
    (h.admissible D F Z u s hw hs hZ k)
    (determinantStages K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
  exact sameTail D (s k)
    (prior K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (hx K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (coldStages K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (zeroStages K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (ho K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (priceStages K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)
    (feeStages K hi a c hnrat F hw hs m hm he I J M D hD Z hZ u hu s h k)

/-- Separate five-input route. It discharges neither selected premise.
The original upward5 and all of its propositions are unchanged. -/
theorem upward5Selected
    (hc : selected74) (hn : selected88)
    (hx : EachStage (@Exchange))
    (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  have h8 := weightedOfGraph (selectedStages hc hn hx ho)
  have comparison : WeightedComparison := length_iff.mp (length_of_positive h8)
  have stable := global_comparison comparison packets localTransport
  have hA : Erdos366Paper.HypothesisA 0.051 := stable
  exact ⟨h8,seriesConverges,stable,hA,Erdos366Paper.theorem_1_1 hA scan⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.selected74
#print axioms Erdos366.Skeleton.Neutral.selected88
#print axioms Erdos366.Skeleton.Neutral.forgetSelection
#print axioms Erdos366.Skeleton.Neutral.restrictConsumer
#print axioms Erdos366.Skeleton.Neutral.selectedGraph
#print axioms Erdos366.Skeleton.Neutral.selectedStages
#print axioms Erdos366.Skeleton.Neutral.upward5Selected
