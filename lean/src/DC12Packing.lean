import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Basic.Real.Basic

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

/-- The second coordinate is in the half-open block of length W. -/
def pack (W a b : ℕ) := a*W+b

variable {W a b c d n : ℕ}

theorem pack_low (W a b : ℕ) : a*W ≤ pack W a b := Nat.le_add_right _ _

theorem pack_before (hb : b < W) (ha : a < n) : pack W a b < n*W := by
  have h := Nat.mul_le_mul_right W ha
  rw [Nat.succ_mul] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left hb (a*W)) h

theorem pack_iff (hb : b < W) : pack W a b < n*W ↔ a < n := by
  refine ⟨fun h => ?_,pack_before hb⟩
  exact lt_of_not_ge (fun he => not_lt_of_ge
    ((Nat.mul_le_mul_right W he).trans (pack_low W a b)) h)

theorem pack_lt (hb : b < W) (ha : a < c) : pack W a b < pack W c d :=
  lt_of_lt_of_le (pack_before hb ha) (pack_low W c d)

theorem pack_eq (hb : b < W) (hd : d < W) (h : pack W a b = pack W c d) :
    a = c ∧ b = d := by
  have eq : a = c := by
    rcases lt_trichotomy a c with hac|hac|hac
    · exact (ne_of_lt (pack_lt hb hac) h).elim
    · exact hac
    · exact (ne_of_lt (pack_lt hd hac) h.symm).elim
  subst c
  exact ⟨rfl,Nat.add_left_cancel h⟩

theorem pack_div (hb : b < W) : pack W a b / W = a := by
  have hW : 0 < W := by omega
  have x : pack W a b / W < a+1 := (Nat.div_lt_iff_lt_mul hW).mpr
    (pack_before hb (Nat.lt_succ_self a))
  have y : a ≤ pack W a b / W := (Nat.le_div_iff_mul_le hW).mpr (pack_low W a b)
  omega

theorem pack_mod (hb : b < W) : pack W a b % W = b := by
  have h := Nat.mod_add_div (pack W a b) W
  rw [pack_div hb,Nat.mul_comm W a,pack] at h
  unfold pack
  omega

end
end Erdos366.GroupOrder
