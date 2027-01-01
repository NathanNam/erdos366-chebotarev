import SK185Box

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

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset

/-- Remove a least-gain label. Once all the other labels have their
distinct witnesses, at least one witness for this label is still free.
Neither the gains nor the level sets need to be strict. -/
theorem pickLast185 {I J : Type} (g : I → ℝ) (P : I → J → Prop)
    (h : ∀ (s : Finset I) i, i ∈ s → (∀ j ∈ s, g i ≤ g j) →
      ∃ w : Finset J, s.card ≤ w.card ∧ ∀ a ∈ w, P i a)
    (s : Finset I) : ∃ f : ↥s → J, Function.Injective f ∧ ∀ i, P i.val (f i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun j => isEmptyElim j, fun j => isEmptyElim j, fun j => isEmptyElim j⟩
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image g hn
    obtain ⟨w,hw,hp⟩ := h s i hi hmin
    obtain ⟨f,hf,hgood⟩ := ih _ (erase_ssubset hi)
    have hc : (univ.image f).card < w.card := by
      apply lt_of_le_of_lt card_image_le
      rw [card_univ, Fintype.card_coe]
      exact (card_lt_card (erase_ssubset hi)).trans_le hw
    have ha : ∃ a ∈ w, ∀ j, f j ≠ a := by
      by_contra! he
      apply hc.not_ge
      apply card_le_card
      intro a hwa
      obtain ⟨j,hj⟩ := he a hwa
      exact mem_image.mpr ⟨j,mem_univ _,hj⟩
    obtain ⟨a,hwa,hmiss⟩ := ha
    let F (j : ↥s) := if hj : j.val = i then a
      else f ⟨j.val,mem_erase.mpr ⟨hj,j.property⟩⟩
    refine ⟨F,?_,?_⟩
    · intro j k he
      apply Subtype.ext
      dsimp only [F] at he
      split at he <;> split at he
      · exact ‹j.val = i›.trans ‹k.val = i›.symm
      · exact (hmiss _ he.symm).elim
      · exact (hmiss _ he).elim
      · exact congrArg (fun j : ↥(s.erase i) => j.val) (hf he)
    · intro j
      dsimp only [F]
      split
      · rw [‹j.val = i›]
        exact hp _ hwa
      · exact hgood ⟨j.val,mem_erase.mpr ⟨‹j.val ≠ i›,j.property⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pickLast185
