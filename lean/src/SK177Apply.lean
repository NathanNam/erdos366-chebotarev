import SK177Limit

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

open Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal

/-- Precise open construction. It is enough to build the short-row test
at a fixed prefix, with no uniform rate in G for the approximation. -/
def construction177 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      (∀ᶠ g : ℕ in atTop, groupedAt175 d (q g) sys) →
      ∀ᶠ G : ℕ in atTop, ready d U (q G) →
      ∀ l : ℕ, 1 ≤ l → l ≤ G^40 → tiles177 d b t U (q G) l sys

theorem consume177 (h : construction177) : selected88 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD b hb
  filter_upwards [h K hi x y hxy m hm he I J M D hD b hb] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hu
  intro hh sys q hc hpf
  unfold neutralAt
  filter_upwards [hu hh sys q hc hpf, hpf] with G hG hg
  exact fun hr l hl hl' => complete177 D b t U (q G) l sys hg (hG hr l hl hl')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.construction177
#print axioms Erdos366.Skeleton.Neutral.consume177
