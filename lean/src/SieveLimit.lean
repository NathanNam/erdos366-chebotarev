import MixedRigid

namespace Sieve366
open Mixed366 Weighted93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

def High (a : ℕ) : Prop :=
  5*2^9111 ≤ a^20*7^35 ∨ 5*2^9111 ≤ weight a^10*7^5

theorem large {a : ℕ} (h : 2^451 ≤ a ∨ 2^910 ≤ weight a) : High a := by
  rcases h with u | v
  · exact Or.inl ((by decide : 5*2^9111 ≤ ((2:ℕ)^451)^20*7^35).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u 20)))
  · exact Or.inr ((by decide : 5*2^9111 ≤ ((2:ℕ)^910)^10*7^5).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left v 10)))

/-- Simultaneous restrictions from either the size or the weight. -/
theorem limits {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) (hi : High (n+1)) :
    tax (n+1) n < 7^35 ∧ block (n+1) 4^5 * block (n+1) 5^4 * deep (n+1)^2 < 7^5 := by
  have hd := deep_pos (n+1)
  have hy := block_pos (n+1) 4
  have hz := block_pos (n+1) 5
  have ht := tax_pos (n+1) n
  rcases hi with hs | hw
  · have split : (n+1)^20 * (block (n+1) 4^35 * block (n+1) 5^64 * deep (n+1)^15) =
        block (n+1) 3^60 * block (n+1) 4^115 * block (n+1) 5^164 * deep (n+1)^35 := by
      rw [show (n+1)^20 = (block (n+1) 3^3 * block (n+1) 4^4 * block (n+1) 5^5 *
        deep (n+1))^20 from congrArg (fun t : ℕ => t^20) (blocks (Nat.succ_pos n) hg)]
      ring
    have bound := (mixed_limit hf hg).trans_le hs
    rw [← split, mul_assoc] at bound
    have cutoff : block (n+1) 4^35 * block (n+1) 5^64 * deep (n+1)^15 * tax (n+1) n < 7^35 := by
      by_contra! bad
      exact bound.not_ge (Nat.mul_le_mul_left _ bad)
    refine ⟨(Nat.le_mul_of_pos_left _ (by positivity)).trans_lt cutoff, ?_⟩
    by_contra! bad
    apply cutoff.not_ge
    calc
      7^35 = ((7:ℕ)^5)^7 := by decide
      _ ≤ (block (n+1) 4^5 * block (n+1) 5^4 * deep (n+1)^2)^7 := Nat.pow_le_pow_left bad _
      _ = block (n+1) 4^35 * block (n+1) 5^28 * deep (n+1)^14 := by ring
      _ ≤ block (n+1) 4^35 * block (n+1) 5^64 * deep (n+1)^15 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by decide)))
          (Nat.pow_le_pow_right hd (by decide))
      _ ≤ _ := Nat.le_mul_of_pos_right _ ht
  · have bound := (budget_bound hf hg).trans_le hw
    have cutoff : rest (n+1) * tax (n+1) n < 7^5 := by
      by_contra! bad
      exact bound.not_ge (Nat.mul_le_mul_left _ bad)
    refine ⟨((Nat.le_mul_of_pos_left _ (rest_pos _)).trans_lt cutoff).trans (by decide), ?_⟩
    exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide : 2 ≤ 9))).trans
      (deep_residue _)).trans_lt ((Nat.le_mul_of_pos_right _ ht).trans_lt cutoff)

end
end Sieve366

#print axioms Sieve366.High
#print axioms Sieve366.large
#print axioms Sieve366.limits
