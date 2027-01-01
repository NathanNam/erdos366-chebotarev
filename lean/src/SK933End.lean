import SK708End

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
variable {D : Type} [Fintype D] (l w : D → ℝ)
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def rank933 (i : D) : ℝ := ((univ.filter (fun j => l j < l i)).card : ℝ)

theorem rankBounds933 (i : D) : 0 ≤ rank933 l i ∧ rank933 l i ≤ Fintype.card D := by
  unfold rank933
  exact ⟨by positivity,by exact_mod_cast card_le_univ _⟩

theorem gap933 {i j : D} (h : l i < l j) : rank933 l i + 1 ≤ rank933 l j := by
  have hsub : univ.filter (fun k => l k < l i) ⊂ univ.filter (fun k => l k < l j) := by
    constructor
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 h⟩
    intro h'
    exact lt_irrefl _ (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ i,h⟩))).2
  unfold rank933
  exact_mod_cast Nat.succ_le_of_lt (card_lt_card hsub)

theorem score933 (hi : Function.Injective l) {R : ℝ} (hr : 0 < R)
    (hw : ∀ i j, l i < l j → w i + R * ((Fintype.card D : ℝ) + 1) ≤ w j)
    (k i : D) (h : k ≠ i) :
    w i + R * (rank933 l k - rank933 l i) ≤ max (w k) (w i) - R := by
  rcases lt_or_gt_of_ne (hi.ne h) with h₁|h₂
  · have h₃ := mul_le_mul_of_nonneg_left (gap933 l h₁) hr.le
    linarith only [h₃,le_max_right (w k) (w i)]
  have h₃ := mul_le_mul_of_nonneg_left (rankBounds933 l k).2 hr.le
  have h₄ := mul_nonneg hr.le (rankBounds933 l i).1
  linarith only [h₃,h₄,hw i k h₂,le_max_left (w k) (w i)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rank933
#print axioms Erdos366.Skeleton.Neutral.rankBounds933
#print axioms Erdos366.Skeleton.Neutral.gap933
#print axioms Erdos366.Skeleton.Neutral.score933
