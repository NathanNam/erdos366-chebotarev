import SK175Selected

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

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open Finset

/-- Choose one candidate meeting every feasible tolerance. The tests
themselves need not form a finite or even a compact set. -/
theorem chooseOnce187 {I : Type} [Fintype I] [Nonempty I] (P : I → ℝ → Prop)
    (hm : ∀ i, Monotone (P i)) :
    ∃ i, ∀ ε, (∃ j, P j ε) → P i ε := by
  by_contra! h
  choose r hr hn using h
  obtain ⟨i,_,hle⟩ := univ.exists_min_image r univ_nonempty
  obtain ⟨j,hj⟩ := hr i
  exact hn j (hm j (hle j (mem_univ j)) hj)

/-- A simultaneous family of bad matrices, one per candidate, would
violate the signed mean estimate at the interior vector. -/
theorem average187 {I T : Type} [Fintype I] [Nonempty I]
    (P : T → Prop) (f : I → T → ℝ) {ε : ℝ}
    (h : ∀ M : I → T, (∀ i, P (M i)) →
      - (∑ i, f i (M i)) / (Fintype.card I : ℝ) ≤ ε) :
    ∃ i, ∀ M, P M → -ε ≤ f i M := by
  by_contra! hn
  choose M hp hf using hn
  have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hf i)
  have hI : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_const,card_univ,nsmul_eq_mul] at hlt
  linarith only [hlt,(div_le_iff₀ hI).mp (h M hp)]

theorem lift187 {s ε h u v : ℝ} (hs : 0 < s) (hs' : s < 1) (he : 0 < ε)
    (hl : -(s*ε/2) ≤ h) (hu : u ≤ s*ε/2) (hv : v ≤ s*ε/2)
    (hm : h ≤ (1-s)*u + s*v) : |v| ≤ ε := by
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hs
    have ht : (1-s)*u ≤ s*ε/2 :=
      (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs'.le)).trans
        (mul_le_of_le_one_left (by positivity) (by linarith))
    linarith only [ht,hm,hl]
  · linarith only [hv,he,mul_le_of_le_one_left he.le hs'.le]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chooseOnce187
#print axioms Erdos366.Skeleton.Neutral.average187
#print axioms Erdos366.Skeleton.Neutral.lift187
