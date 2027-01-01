import FullWindow

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem three_le_one (u : ℕ) : (u^2+u+1).factorization 3 ≤ 1 := by
  by_contra! h
  have hv := (Nat.prime_three.pow_dvd_iff_le_factorization
    (show u^2+u+1 ≠ 0 by omega)).mpr (show 2 ≤ (u^2+u+1).factorization 3 by omega)
  have t : (u^2+u+1)%9=0 := Nat.mod_eq_zero_of_dvd hv
  rw [Nat.add_mod,Nat.add_mod (u^2),Nat.pow_mod] at t
  have hu := Nat.mod_lt u (by decide : 0<9)
  interval_cases (u%9) <;> norm_num at t

/-- A common exponent divisor away from 3 would make the whole
    cyclotomic factor a power or three times one. -/
theorem primitive_exponent {u k : ℕ} (hpow : ∀ m : ℕ,
    u^2+u+1 ≠ m^k ∧ u^2+u+1 ≠ 3*m^k) :
    ∃ p ∈ (u^2+u+1).primeFactors, p ≠ 3 ∧ ¬ k ∣ (u^2+u+1).factorization p := by
  let a := u^2+u+1
  have ha : a ≠ 0 := by unfold a; omega
  by_contra! h
  let s := a.primeFactors.erase 3
  let m := ∏ p ∈ s, p^(a.factorization p/k)
  have hprod : (∏ p ∈ s, p^a.factorization p) = m^k := by
    unfold m
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl ?_
    intro p hp
    obtain ⟨h3,hd⟩ := Finset.mem_erase.mp hp
    rw [← pow_mul,Nat.div_mul_cancel (show k ∣ a.factorization p from h p hd h3)]
  have he := Nat.prod_primeFactors_pow_factorization ha
  by_cases h3 : 3 ∈ a.primeFactors
  · have hl : 1 ≤ a.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization ha).mp
        (by simpa using (Nat.mem_primeFactors.mp h3).2.1)
    have hone := le_antisymm (show a.factorization 3 ≤ 1 from three_le_one u) hl
    rw [← Finset.mul_prod_erase _ _ h3,hone,pow_one,hprod] at he
    exact (hpow m).2 he
  · have hs : s = a.primeFactors := Finset.erase_eq_of_notMem h3
    rw [hs] at hprod
    exact (hpow m).1 (he.trans hprod)

end Odd366
#print axioms Odd366.three_le_one
#print axioms Odd366.primitive_exponent
