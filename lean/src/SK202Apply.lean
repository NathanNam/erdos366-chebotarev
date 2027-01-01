import SK202End
import SK177Apply
import SK148Range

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
open Global366.RealLocal

/-- The remaining local requirement is imposed only on the calibrated
plans in the actual application of 8.8. -/
def supply202 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      (∀ᶠ g : ℕ in atTop, groupedAt175 d (q g) sys) →
      ∀ᶠ G : ℕ in atTop, ready d U (q G) →
      ∀ l : ℕ, 1 ≤ l → l ≤ G^40 → resonant202 d b t U (q G) l


theorem construct202 (hr : ShortRows.shortRows86) (h : supply202) : construction177 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD b hb
  filter_upwards [h K hi x y hxy m hm he I J M D hD b hb] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hu
  intro hh sys q hc hpf
  filter_upwards [hu hh sys q hc hpf,floors D q hc.2.1.1] with G hG hf
  intro hready l hl hle
  exact tiles202 D b t U (q G) l sys hr hi hxy hm he hD hb ht hf (hG hready l hl hle)

theorem selected202 (hr : ShortRows.shortRows86) (h : supply202) : selected88 :=
  consume177 (construct202 hr h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply202
#print axioms Erdos366.Skeleton.Neutral.construct202
#print axioms Erdos366.Skeleton.Neutral.selected202
