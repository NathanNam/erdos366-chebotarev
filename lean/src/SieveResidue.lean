import ClassEnd

namespace Sieve366
open Mixed366 Weighted93
set_option autoImplicit false
set_option exponentiation.threshold 12000

/-- A coefficient congruent to ±4 modulo 9 forces the improved bounds at 3. -/
theorem residues {n x d : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 5*2^9111 ≤ (n+1)^20*7^35 ∨ 5*2^9111 ≤ weight (n+1)^10*7^5)
    (hc : x.Coprime 6) (he : n+1=x^3*d) (hd : d%9=4 ∨ d%9=5) : False := by
  have hr : (n+1)%9=4 ∨ (n+1)%9=5 := by
    rw [he, Nat.mul_mod]
    rcases CubeTail366.cube_mod_nine hc with u|u <;> rcases hd with v|v <;>
      rw [u,v] <;> decide
  have hm : n%9=4 := by
    have h9 := CubeTail366.three_powerful hn hf
    omega
  rcases hi with ha|hw
  · have hs := CubeTail366.ceiling hf hg hm
    exact (by decide : ¬ (5:ℕ)*2^9111 ≤ (2^432)^20*7^35)
      (ha.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs.le _)))
  · have hs := Class366.good_cut hn hf hg (.inl hm)
    exact (by decide : ¬ (5:ℕ)*2^9111 ≤ (2^864)^10*7^5)
      (hw.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs.le _)))

end Sieve366

#print axioms Sieve366.residues
