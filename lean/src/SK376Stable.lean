import SK364Order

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


open Finset
variable {I J : Type} [Fintype I]
set_option maxHeartbeats 1300000

theorem lex376 (s r : I → ℕ) {i j : I} :
    pair364 s r i ≤ pair364 s r j ↔ s i < s j ∨ (s i = s j ∧ r i ≤ r j) := by
  refine ⟨fun h => pairLE364 _ _ h,?_⟩
  rintro (h|⟨h,hr⟩)
  · by_contra! h₀
    rcases pairLE364 s r h₀.le with hl|he
    · exact hl.asymm h
    · exact h.ne he.1.symm
  · unfold pair364
    rw [h]
    exact Nat.add_le_add_left hr _

theorem stable376 (s r : I → ℕ) (hr : Function.Injective r) :
    Function.Injective (pair364 s r) := by
  intro i j h
  have h₁ := pairLE364 s r h.le
  have h₂ := pairLE364 s r h.ge
  apply hr
  omega

theorem restrict376 (s r : I → ℕ) (p : J → ℕ) (e : J → I)
    (h : ∀ i j, p i ≤ p j ↔ r (e i) ≤ r (e j))
    (hs : ∀ i j, p i ≤ p j → s (e i) ≤ s (e j)) (i j : J) :
    p i ≤ p j ↔ pair364 s r (e i) ≤ pair364 s r (e j) := by
  rw [lex376]
  constructor
  · intro hij
    rcases (hs _ _ hij).lt_or_eq with ha|ha
    · exact Or.inl ha
    · exact Or.inr ⟨ha,(h _ _).mp hij⟩
  · rintro (ha|⟨_,hr⟩)
    · exact le_of_not_gt fun hj => ha.not_ge (hs _ _ hj.le)
    · exact (h _ _).mpr hr

theorem interval376 (s r : I → ℕ) (f : I → J)
    (h : ∀ i j, s i = s j ↔ f i = f j) (i j l : I)
    (h₀ : pair364 s r i ≤ pair364 s r j) (h₁ : pair364 s r j ≤ pair364 s r l)
    (he : f i = f l) : f i = f j := by
  have ha := pairLE364 _ _ h₀
  have hb := pairLE364 _ _ h₁
  have hc := (h _ _).mpr he
  apply (h _ _).mp
  omega


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lex376
#print axioms Erdos366.Skeleton.Neutral.stable376
#print axioms Erdos366.Skeleton.Neutral.restrict376
#print axioms Erdos366.Skeleton.Neutral.interval376
