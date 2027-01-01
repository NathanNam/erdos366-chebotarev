import GramIdentity

/-! Reversing both coordinates interchanges the two diagonal indices. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Finset SymStep
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ}

theorem flip_diag {i : ℕ} (hi : i ≤ n) (a b c d : ℂ) :
    entry n i i a b c d = entry n (n-i) (n-i) d c b a := by
  unfold entry
  rw [show n-(n-i) = i by omega]
  conv_rhs =>
    rw [sum_comm, ← sum_range_reflect]
  refine sum_congr rfl fun h hh => ?_
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hh' : h ≤ i := Nat.le_of_lt_succ (mem_range.mp hh)
  have hk' : k ≤ n-i := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Nat.choose_symm hh', Nat.choose_symm hk',
    show n-i-(n-i-k) = k by omega, show i-(i-h) = h by omega]
  split
  next h₁ =>
    rw [ite_eq_left (by omega)]
    ring
  next h₁ => rw [ite_eq_right (by omega)]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross

#print axioms flip_diag
