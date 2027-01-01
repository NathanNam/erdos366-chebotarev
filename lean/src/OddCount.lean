import OddBase

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

open Weighted93
variable {u n : ℕ}

theorem prime_mem (hn : 0<n) (he : n+1=u^3) :
    (∀ p, atPrime n u p → p ∈ n.primeFactors) ∧
    (∀ r, Nat.Prime r → r ∣ u-1 → r ∈ n.primeFactors) := by
  have en := pred_factor (root_gt hn he) he
  constructor
  · rintro p ⟨hp,_,_,_,_,hd⟩
    have dv := (dvd_pow_self p (by decide : 2≠0)).trans hd
    exact Nat.mem_primeFactors.mpr ⟨hp,by rw [en]; exact dvd_mul_of_dvd_right dv _,hn.ne'⟩
  · intro r hp hd
    exact Nat.mem_primeFactors.mpr ⟨hp,by rw [en];exact dvd_mul_of_dvd_left hd _,hn.ne'⟩

theorem three (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    3 ≤ n.primeFactors.card := by
  have hu := root_gt hn he
  have hne : u-1≠1 := by
    intro h
    rw [show u=2 by omega] at he
    have h7 : n=7 := by omega
    have ht := hf 7 (Nat.mem_primeFactors.mpr ⟨by decide,by rw [h7],hn.ne'⟩)
    rw [h7] at ht
    exact (by decide : ¬ (7:ℕ)^2 ∣ 7) ht
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨p,q,hp,hq,hpq,_⟩ := (all_cubes hn hf he).1
  have hpr : p ≠ r := fun eq => hp.2.2.2.1 (eq.symm ▸ hd)
  have hqr : q ≠ r := fun eq => hq.2.2.2.1 (eq.symm ▸ hd)
  obtain ⟨a,b⟩ := prime_mem hn he
  have hs : ({p,q,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp [Finset.insert_subset_iff,a p hp,a q hq,b r hr hd]
  simpa [hpq,hpr,hqr] using Finset.card_le_card hs

theorem four (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hi : (2^150+1)^3<u^3) (hb : u^3<2^456) (hc : Nat.Coprime u 6) :
    4 ≤ n.primeFactors.card := by
  obtain ⟨h2,r,hr,hne,hd⟩ := odd_in_pred hi hb hc
  obtain ⟨p,q,hp,hq,hpq,_⟩ := (all_cubes hn hf he).1
  have hpr : p ≠ r := fun eq => hp.2.2.2.1 (eq.symm ▸ hd)
  have hqr : q ≠ r := fun eq => hq.2.2.2.1 (eq.symm ▸ hd)
  have hp2 : p≠2 := by have := hp.2.1;omega
  have hq2 : q≠2 := by have := hq.2.1;omega
  obtain ⟨a,b⟩ := prime_mem hn he
  have hs : ({p,q,r,2} : Finset ℕ) ⊆ n.primeFactors := by
    simp [Finset.insert_subset_iff,a p hp,a q hq,b r hr hd,b 2 Nat.prime_two h2]
  simpa [hpq,hpr,hqr,hp2,hq2,hne] using Finset.card_le_card hs

end Odd366
#print axioms Odd366.prime_mem
#print axioms Odd366.three
#print axioms Odd366.four
