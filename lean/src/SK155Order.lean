import SK155OrderRows
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

open Erdos366.DMap
variable (b : Stage d) (τ : E →ₐ[ℚ] ℂ)

/-- An earlier column is in a strictly earlier block, unless the blocks coincide. -/
theorem colEarlier (ho : ordered d b) (i j : Coord n S) (h : b.yOrd i < b.yOrd j) :
    d.form.priority (block i) < d.form.priority (block j) ∨ block i = block j := by
  have he : d.form.priority (block i) ≤ d.form.priority (block j) :=
    le_of_not_gt (fun hc => (ho.1 j i hc).not_ge h.le)
  rcases he.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr (d.form.unique heq)

/-- In either basis, previous blocks of a symmetric row can only be scalar.
Within the block, the order is strictly decreasing in the first exponent. -/
theorem colPrevBlock (ho : ordered d b) (f : Option (Σ p : Nat.Primes, PPlace E p.val))
    (i : Fin (n+1)) :
    colPrev d b τ f (.inl i) = restrictTo d none
      (fun w => ∀ j : Fin (n+1), i < j → (∑ l, colRow d b τ f (.inl j) l * w l) = 0) := by
  funext w
  apply propext
  constructor
  · intro h
    refine ⟨?_,fun j hj => h _ (ho.2.1 i j hj)⟩
    intro k hk
    cases k with
    | inl l => exact (lt_irrefl (d.form.priority none) hk).elim
    | inr s =>
      have hs := h _ (ho.1 (.inr s) (.inl i) hk)
      rwa [colScalarDot] at hs
  · intro h k hk
    cases k with
    | inl l =>
      apply h.2 l
      rcases lt_trichotomy i l with hl | hl | hl
      · exact hl
      · subst l
        exact (lt_irrefl _ hk).elim
      · exact ((ho.2.1 l i hl).not_ge hk.le).elim
    | inr s =>
      rw [colScalarDot]
      rcases colEarlier d b ho (.inr s) (.inl i) hk with hs | hs
      · exact h.1 _ hs
      · change some s = none at hs
        contradiction

theorem colPrevSym (ho : ordered d b) (i : Fin (n+1)) :
    colPrev d b τ none (.inl i) =
      restrictTo d none (fun w => ∀ j : Fin (n+1), i < j → w (.inl j) = 0) := by
  rw [colPrevBlock d b τ ho]
  simp only [colIdDot]

theorem colPrevScalar (ho : ordered d b) (j : S) :
    colPrev d b τ none (.inr j) = restrictTo d (some j) (fun _ => True) := by
  funext w
  apply propext
  constructor
  · intro h
    refine ⟨fun i hi => ?_,trivial⟩
    have hs := h _ (ho.1 i (.inr j) hi)
    rwa [colIdDot] at hs
  · intro h i hi
    rw [colIdDot]
    rcases colEarlier d b ho i (.inr j) hi with he | he
    · exact h.1 _ he
    · cases i with
      | inl k =>
        change none = some j at he
        contradiction
      | inr k =>
        change some k = some j at he
        have eq := Option.some.inj he
        subst k
        exact (lt_irrefl _ hi).elim

theorem colPrevFlag (ho : ordered d b) (p : Nat.Primes) (v : PPlace E p.val)
    (i : Fin (n+1)) :
    colPrev d b τ (some ⟨p,v⟩) (.inl i) =
      restrictTo d none (fun w => ∀ j : Fin (n+1), i < j →
        (∑ k, flagRow (b.family p v).f j k * w k) = 0) := by
  rw [colPrevBlock d b τ ho]
  simp only [colRowFlag]

end
end Erdos366.Skeleton.Neutral
