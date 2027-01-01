import SK1495End
import SK1496PureF
import SK1496MixedEnd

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

set_option maxHeartbeats 4400000
set_option maxRecDepth 20000


def framed7211496 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ (pr : Finset Nat.Primes) (cap : ℝ), 0 < cap →
    ∃ sys : WindowPrice.System E, frame1492 sys ∧
    ∃ (p₀ : ℕ → ℕ) (q : ∀ G : ℕ, Plan d G), splitSequence E pr p₀ ∧
      common d sys pr q ∧ costClause d sys p₀ pr cap (fun G => XZ d (q G))

theorem forgetBasis1496 (h : framed7211496) : basis721 := by
  intro K _ _ _ hi a b hab m hm he I J T _ _ _ D hD pr v hv
  obtain ⟨sys,hf,p,q,hp,hq,hc⟩ := h K hi a b hab m hm he I J T D hD pr v hv
  exact ⟨sys,pair1492 hf,p,q,hp,hq,hc⟩

omit [IsGalois ℚ E] in
theorem bothTests1496 (r : Matrix (Padded d) (Coord n S) (𝓞 E))
    (hr : rowConditions d r)
    (xo : Padded d ≃ Fin (Fintype.card (Padded d)))
    (yo : Coord n S ≃ Fin (Fintype.card (Coord n S)))
    (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (hp : 0 < cap) (q : ∀ G, Plan d G)
    (hs : splitSequence E pr p₀)
    (hc : costClause d sys p₀ pr cap (fun G => XZ d (q G))) :
    tests d r xo yo sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G)) := by
  intro ε he
  exact (pureTests1496 d r xo yo hr sys p₀ pr cap hp q hc ε he).and
    (mixed1496 d sys p₀ pr cap q hs hp.le hc ε he)

theorem fromBasis1496 (h : basis721) : calibration74 := by
  intro K _ _ _ hi a b hab m hm he I J T _ _ _ D hD r hr xo yo pr v hv
  obtain ⟨sys,hf,p,q,hp,hq,hc⟩ := h K hi a b hab m hm he I J T D hD pr v hv
  exact ⟨sys,hf,q,hq,bothTests1496 D r hr xo yo sys p pr v hv q hp hc⟩

theorem calibrationPlan1496 (h : framed7211496) : remaining1492 := by
  intro K _ _ _ hi a b hab m hm he I J T _ _ _ D hD r hr xo yo pr v hv
  obtain ⟨sys,hf,p,q,hp,hq,hc⟩ := h K hi a b hab m hm he I J T D hD pr v hv
  exact ⟨sys,hf,q,hq,bothTests1496 D r hr xo yo sys p pr v hv q hp hc⟩

theorem selected1496 (h : framed7211496) : selected74 :=
  select1492 (calibrationPlan1496 h)

theorem upward3Basis1496 (h : framed7211496) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  upward3Compact (selected1496 h) ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.framed7211496
#print axioms Erdos366.Skeleton.Neutral.forgetBasis1496
#print axioms Erdos366.Skeleton.Neutral.bothTests1496
#print axioms Erdos366.Skeleton.Neutral.fromBasis1496
#print axioms Erdos366.Skeleton.Neutral.calibrationPlan1496
#print axioms Erdos366.Skeleton.Neutral.selected1496
#print axioms Erdos366.Skeleton.Neutral.upward3Basis1496
