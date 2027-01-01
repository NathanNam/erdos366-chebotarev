import SK314Box
import SK313End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal
open Read366 Profile366 Fontaine93
set_option maxHeartbeats 9500000
set_option maxRecDepth 9000
set_option exponentiation.threshold 600

/-- This input concerns scalar labels only, at the marked points and
in fields where the budget construction succeeds. -/
def markedScalars314 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : F, Nonrational x y → HasPacket x y →
    ∀ A : ℤ, A ≤ -(2^60) → ∀ Z u : F, Z^2+Z+1=0 → FullPoly (A:F) u=0 →
    x/y = (1-u)/(Z-Z^2*u) → scalarPoint312 x y

theorem fromElements314 (h : elements278) : markedScalars314 := by
  intro F _ _ _ hi a b hx _ _ _ _ _ _ _ _
  exact restrict312 h hi hx

theorem stageLimit314 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hi : Imaginary E) (hx : Nonrational x y) (hn : 0 < n) (he : Even n)
    (hd : d.Regular) (T : Family E) (hw : Wdata x y T) (hs : SlotStable x y T)
    (Y : System E (Module.finrank ℚ E) n) (hY : d.ExactFamily Y T)
    (hc : selected74) (hr : scalarPoint312 x y) (ho : EachStage (@Old)) :
    d.Weighted Y T := by
  apply (d.byLength_iff Y he).mp
  intro t ht'
  have ht := d.positive_bound t ht'
  obtain ⟨s,h⟩ := stageExistence E hi x y hx T hw hs n hn he P S L d hd Y hY t ht
  have hrr (k : ℕ) : graphRR d (s k) := by
    apply graph313 d hA hz hu ha (s k) hc hr hi hx hn he hd
      (h.admissible d T Y t s hw hs hY k)
      (determinantStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
    exact sameTail d (s k)
      (prior E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (exchange198 E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (coldStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (zeroStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (ho E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (priceStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (feeStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)


  exact (d.positive_iff Y T t).mp
    (removeScale d T Y t s hn he hw ht h hrr (realizedBlocks d T Y t s h)
      (realizedFlags d T Y t s h))

theorem comparison314 (hc : selected74) (hr : markedScalars314) (ho : EachStage (@Old)) :
    Comparison200 := by
  apply box314
  intro F _ _ _ hi a b hx hp A hA Z u hz hu ha T hw hs
  have h := hr F hi a b hx hp A hA Z u hz hu ha
  obtain ⟨m,hm,he,I,J,M,_,_,_,p,hd,hb⟩ := hp
  obtain ⟨Y,hY⟩ := p.exact_family hw
  exact p.comparison Y hi hx hw (p.represents hY) hm he
    (stageLimit314 p hA hz hu ha hi hx hm he hd T hw ((slotStable_iff hx).mpr hs) Y hY hc h ho) hb

/-- Restricted to the application. No universal weighted comparison
or unrestricted stable comparison is asserted. -/
theorem upward4Marked (hc : selected74) (hr : markedScalars314) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  finish_direct (comparison314 hc hr ho) scan


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markedScalars314
#print axioms Erdos366.Skeleton.Neutral.fromElements314
#print axioms Erdos366.Skeleton.Neutral.stageLimit314
#print axioms Erdos366.Skeleton.Neutral.comparison314
#print axioms Erdos366.Skeleton.Neutral.upward4Marked
