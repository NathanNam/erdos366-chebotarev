import SievePay
import SieveTop
import SieveLimit
import SieveResidue
import SieveSmall

namespace Sieve366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

open Weighted93
variable {n : ℕ}

theorem not_fifth (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : High (n+1)) : (n+1).factorization 5 ≠ 5 := by
  intro h5
  obtain ⟨_,hw,ha,_⟩ := fifth hf hg h5
  rcases hi with u|v
  · exact (by decide : ¬ (5:ℕ)*2^9111 ≤ (2^445)^20*7^35)
      (u.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha.le _)))
  · exact (by decide : ¬ (5:ℕ)*2^9111 ≤ (2^903)^10*7^5)
      (v.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw.le _)))

theorem high_cube (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : High (n+1)) :
    n.factorization 3 ≤ 2 ∧ ∃ u : ℕ, n+1=u^3 ∧ Squarefree u ∧ Nat.Coprime u 6 ∧
      Factor366.primitiveHit n u := by
  obtain ⟨ht,lim⟩ := limits hf hg hi
  obtain ⟨h2,h3,hv⟩ := remove (Nat.succ_pos n) hg ht
  have hd := small_deep h2 lim
  have he := blocks (Nat.succ_pos n) hg
  rw [hd,mul_one] at he
  rw [hd,one_pow,mul_one] at lim
  have hd' : block (n+1) 3 ∣ n+1 := by
    exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self (block (n+1) 3) (by decide : 3≠0)) (block (n+1) 4^4)) (block (n+1) 5^5)) (dvd_of_eq he.symm)
  have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ block (n+1) 3 from fun u => h2 (u.trans hd'))
  have c3 := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ block (n+1) 3 from fun u => h3 (u.trans hd'))
  have hc := (c2.mul_left c3).symm
  rcases shapes h2 h3 he (block_pos _ _) (block_pos _ _) lim with
    ⟨u,v|v|v|v⟩ | ⟨u,v⟩
  · have e : n+1 = block (n+1) 3 ^ 3 := by simpa only [u,v,one_pow,mul_one] using he
    exact ⟨hv,_,e,block_squarefree _ _ (by decide),hc,Factor366.all_cubes hn hf e⟩
  · have eq := block_value (n+1) 5 5 (by decide)
    rw [v,ite_eq_right (not_fifth hf hg hi)] at eq
    rw [(by decide : Nat.Prime 5).factorization,Finsupp.single_eq_same] at eq
    exact False.elim (one_ne_zero eq)
  · exact (residues hn hf hg hi hc (d:=7^5) (by simpa only [u,v,one_pow,mul_one] using he)
      (by decide)).elim
  · exact (residues hn hf hg hi hc (d:=11^5) (by simpa only [u,v,one_pow,mul_one] using he)
      (by decide)).elim
  · exact (residues hn hf hg hi hc (d:=5^4) (by simpa only [u,v,one_pow,mul_one] using he)
      (by decide)).elim

theorem noncube (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h : ∀ u : ℕ, n+1 ≠ u^3) :
    (n+1)^20*7^35 < 5*2^9111 ∧ weight (n+1)^10*7^5 < 5*2^9111 ∧
    n+1 < 2^451 ∧ weight (n+1) < 2^910 := by
  have no : ¬ High (n+1) := by
    intro hi
    obtain ⟨_,u,he,_⟩ := high_cube hn hf hg hi
    exact h u he
  exact ⟨lt_of_not_ge (fun ha => no (.inl ha)),lt_of_not_ge (fun hw => no (.inr hw)),
    lt_of_not_ge (fun ha => no (large (.inl ha))),lt_of_not_ge (fun hw => no (large (.inr hw)))⟩

theorem upper_band (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ weight (n+1)) :
    2^455 ≤ n+1 ∧ n+1 < 2^456 ∧ n.factorization 3 ≤ 2 ∧
      ∀ p ∈ (n+1).primeFactors, 3 < p ∧ (n+1).factorization p=3 :=
  top_size hn hf hg hi (not_fifth hf hg (large (.inr hi)))

theorem even_class (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h : Factor366.noOdd n) : n+1 < 2^451 ∧ weight (n+1) < 2^910 :=
  (noncube hn hf hg (Factor366.no_cube hn hf h)).2.2

end
end Sieve366
#print axioms Sieve366.not_fifth
#print axioms Sieve366.high_cube
#print axioms Sieve366.noncube
#print axioms Sieve366.upper_band
#print axioms Sieve366.even_class
