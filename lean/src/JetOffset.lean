import JetWalk

/-! Denominator valuations account for the difference between the
numerator cokernel and normalized reads. -/
namespace Global366.Jet.Table
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Finset
noncomputable section
set_option autoImplicit false
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}
variable (B : Table F S ι m) [Fintype ι]

def denCost (k : ι → ℕ) : ℝ :=
  ∑ i, B.discount i * (k i : ℝ) * ord p ((B.pt i).θ (B.den i))

theorem denCost_zero : B.denCost 0 = 0 := by simp [denCost]

variable [DecidableEq ι]

theorem denCost_bump (k : ι → ℕ) (i : ι) :
    B.denCost (bump k i) = B.denCost k + B.discount i * ord p ((B.pt i).θ (B.den i)) := by
  rw [denCost,denCost,← sub_eq_iff_eq_add',← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp only [bump,ite_true,Nat.cast_add,Nat.cast_one]
    ring
  · intro j _ hj
    simp [bump,hj]

end
end Global366.Jet.Table

#print axioms Global366.Jet.Table.denCost_zero
#print axioms Global366.Jet.Table.denCost_bump
