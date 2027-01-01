import SupplyLevels

/-! Pairwise increments of Section E6 with the profile itself as envelope.
The real factors a and b are the two marked weights. -/
namespace Global366.LevelClip
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def shift (a : ℝ) (x h : ℕ) := a * (min x h : ℕ)

def gap (a : ℝ) (x h : ℕ) := a * h - shift a x h

/-- The two terms of (E6:increments), each including the two ends. -/
def increment (a b : ℝ) (L H x : ℕ) :=
  (shift a x H - shift a x L) * (gap b x L + gap b x H) +
  (shift b x H - shift b x L) * (gap a x L + gap a x H)

def poly (D d : ℝ) := d * (d+1) * (3*D-2*d-1) / 3

def primitive (a b : ℝ) (L H x : ℕ) :=
  a*b*poly (H - (L:ℝ)) ((min x H : ℕ) - ((min x L : ℕ):ℝ))

theorem increment_eq (a b : ℝ) {L H : ℕ} (le : L ≤ H) (x : ℕ) :
    increment a b L H x =
    2*a*b*((min x H : ℕ)-((min x L : ℕ):ℝ))*(H-((min x H : ℕ):ℝ)) := by
  unfold increment gap shift
  rcases le_total x L with h|h
  · rw [min_eq_left h,min_eq_left (h.trans le)]
    ring
  · rw [min_eq_right h]
    ring

theorem increment_diff (a b : ℝ) {L H : ℕ} (le : L ≤ H) (x : ℕ) :
    increment a b L H (x+1) = primitive a b L H (x+1) - primitive a b L H x := by
  rw [increment_eq a b le]
  unfold primitive poly
  by_cases hx : x < L
  · rw [min_eq_left (show x+1 ≤ L by omega),min_eq_left (show x+1 ≤ H by omega),
        min_eq_left hx.le,min_eq_left (hx.le.trans le)]
    ring
  · rw [min_eq_right (show L ≤ x+1 by omega), min_eq_right (show L ≤ x by omega)]
    by_cases hy : x < H
    · rw [min_eq_left (show x+1 ≤ H by omega),min_eq_left hy.le,Nat.cast_add,Nat.cast_one]
      ring
    · rw [min_eq_right (show H ≤ x+1 by omega),min_eq_right (show H ≤ x by omega)]
      ring

def cost (a b : ℝ) (q L H : ℕ) := ∑ i ∈ range q, increment a b L H (i+1)

/-- One whole round, including zero steps and unmarked weights. -/
theorem cost_eq (a b : ℝ) {q L H : ℕ} (le : L ≤ H) (h : H ≤ q) :
    cost a b q L H = a*b*(H - (L:ℝ))*((H - (L:ℝ))^2-1)/3 := by
  unfold cost
  simp_rw [increment_diff a b le]
  rw [sum_range_sub]
  unfold primitive poly
  rw [min_eq_right h,min_eq_right (le.trans h), min_eq_left (Nat.zero_le H),
      min_eq_left (Nat.zero_le L), Nat.cast_zero]
  ring

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms increment_eq
#print axioms increment_diff
#print axioms cost_eq
