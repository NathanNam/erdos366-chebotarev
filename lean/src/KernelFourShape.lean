import OddLimit
namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

open Odd366
variable {u n r : ℕ}

/-- Once an odd prime in u−1 is specified, the two primes forced in the
quadratic factor exhaust the four-prime allowance. -/
theorem four_shape (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hcnt : n.primeFactors.card ≤ 4) (h2 : 2 ∣ u-1)
    (hr : Nat.Prime r) (hne : r ≠ 2) (hd : r ∣ u-1) :
    u-1 = r^(u-1).factorization r * 2^(u-1).factorization 2 := by
  obtain ⟨p,q,hp,hq,hpq,_⟩ := (all_cubes hn hf he).1
  have hpr : p ≠ r := fun eq => hp.2.2.2.1 (eq.symm ▸ hd)
  have hqr : q ≠ r := fun eq => hq.2.2.2.1 (eq.symm ▸ hd)
  have hp2 : p≠2 := by have := hp.2.1;omega
  have hq2 : q≠2 := by have := hq.2.1;omega
  obtain ⟨a,b⟩ := prime_mem hn he
  have hs : ({p,q,r,2} : Finset ℕ) ⊆ n.primeFactors := by
    simp [Finset.insert_subset_iff,a p hp,a q hq,b r hr hd,b 2 Nat.prime_two h2]
  have eq := Finset.eq_of_subset_of_card_le hs (by simpa [hpq,hpr,hqr,hp2,hq2,hne] using hcnt)
  have hu := root_gt hn he
  have hu' : u-1 ≠ 0 := by omega
  have hu2 : (u-1).primeFactors = {r,2} := by
    ext s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨hsp,hsd,_⟩ := Nat.mem_primeFactors.mp h
      have ht := b s hsp hsd
      rw [← eq] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|ht
      · exact (hp.2.2.2.1 hsd).elim
      · exact (hq.2.2.2.1 hsd).elim
      · exact ht
    · rintro (rfl|rfl)
      · exact Nat.mem_primeFactors.mpr ⟨hr,hd,hu'⟩
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hu'⟩
  have hz := Nat.prod_primeFactors_pow_factorization hu'
  rwa [hu2, Finset.prod_insert (by simpa using hne), Finset.prod_singleton] at hz

theorem exact_three (hn : 0<n) (he : n+1=u^3) (h3 : 3 ∣ n)
    (hv : n.factorization 3 ≤ 2) :
    3 ∣ u-1 ∧ (u-1).factorization 3=1 := by
  have hu := root_gt hn he
  have du : 3 ∣ u-1 := by
    have hm : u^3%3 = 1 := by omega
    rw [Nat.pow_mod] at hm
    have h : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
    rcases h with e|e|e <;> rw [e] at hm <;> first | contradiction | omega
  have hu' : u-1 ≠ 0 := by omega
  have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hu').mp
    (show 3^1 ∣ u-1 by simpa using du)
  have hlo : ¬ 2 ≤ (u-1).factorization 3 := by
    intro h
    obtain ⟨m,hm⟩ := (Nat.prime_three.pow_dvd_iff_le_factorization hu').mpr h
    have d : 3^3 ∣ n := by
      refine ⟨m+9*m^2+27*m^3,?_⟩
      apply Nat.add_right_cancel (m:=1)
      rw [he,show u=9*m+1 by omega]
      ring
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp d
    omega
  exact ⟨du,by omega⟩

end Kernel366
#print axioms Kernel366.four_shape
#print axioms Kernel366.exact_three
