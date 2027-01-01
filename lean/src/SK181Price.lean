import SK181Tile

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


def prefix181 (b : Stage d) (t : Option S → ℝ) (U : ℝ)
    (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G) : Prop :=
  ∀ᶠ G : ℕ in atTop, ready d U (q G) →
    ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      needed181 d b t U (q G) l sys

theorem prefixOf181 (b : Stage d) (t : Option S → ℝ) (U : ℝ)
    (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
    (hp : ∀ᶠ g : ℕ in atTop, groupedAt175 d (q g) sys) :
    prefix181 d b t U sys q := by
  filter_upwards [hp] with G hg
  exact fun _ l _ _ => narrow181 d b t U (q G) l sys hg

/-- Keep the original user of calibration, including the original choice
of rows and orders. Price tests are confined to stages using that choice. -/
def priced74 : Prop :=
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
      (∀ (b : Stage d), inputs d b → b.rows = rows → b.xOrd = xOrd →
        b.yOrd = yOrd → b.pr = pr → ∀ t : Option S → ℝ, gaps d b 0 t →
        high d b t cap → prefix181 d b t cap sys q) ∧
      tests d rows xOrd yOrd sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G))

def priced88 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      prefix181 d b t U sys q → neutralAt d b t U sys q

def build181 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      prefix181 d b t U sys q →
      ∀ᶠ G : ℕ in atTop, ready d U (q G) →
      ∀ l : ℕ, 1 ≤ l → l ≤ G^40 → tiles177 d b t U (q G) l sys


theorem choose181 (h : selected74) : priced74 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD rows hr xo yo pr u hu
  obtain ⟨sys,hp,q,ha,hg,ht⟩ := h K hi x y hxy m hm he I J M D hD rows hr xo yo pr u hu
  exact ⟨sys,hp,q,ha,fun b _ _ _ _ _ t _ _ => prefixOf181 D b t u sys q hg,ht⟩

theorem forget181 (h : priced74) : calibration74 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD rows hr xo yo pr u hu
  obtain ⟨sys,hp,q,ha,_,ht⟩ := h K hi x y hxy m hm he I J M D hD rows hr xo yo pr u hu
  exact ⟨sys,hp,q,ha,ht⟩

theorem restrict181 (h : neutral88) : priced88 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD b hb
  filter_upwards [h K hi x y hxy m hm he I J M D hD b hb] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hu
  exact fun hh sys q hs _ => hu hh sys q hs

theorem full181 (h : priced88) : selected88 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD b hb
  filter_upwards [h K hi x y hxy m hm he I J M D hD b hb] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hu
  exact fun hh sys q hs hpf => hu hh sys q hs (prefixOf181 D b t U sys q hpf)

theorem buildFull181 (h : build181) : construction177 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD b hb
  filter_upwards [h K hi x y hxy m hm he I J M D hD b hb] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hu
  exact fun hh sys q hs hpf => hu hh sys q hs (prefixOf181 D b t U sys q hpf)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefix181
#print axioms Erdos366.Skeleton.Neutral.prefixOf181
#print axioms Erdos366.Skeleton.Neutral.priced74
#print axioms Erdos366.Skeleton.Neutral.priced88
#print axioms Erdos366.Skeleton.Neutral.build181
#print axioms Erdos366.Skeleton.Neutral.choose181
#print axioms Erdos366.Skeleton.Neutral.forget181
#print axioms Erdos366.Skeleton.Neutral.restrict181
#print axioms Erdos366.Skeleton.Neutral.full181
#print axioms Erdos366.Skeleton.Neutral.buildFull181
