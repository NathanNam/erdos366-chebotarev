import OddFactorsCore

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 1000000

def atPrime (n u p : ℕ) : Prop :=
  Nat.Prime p ∧ 7 ≤ p ∧ p%3=1 ∧ ¬p ∣ u-1 ∧
  n.factorization p=(u^2+u+1).factorization p ∧ p^2 ∣ (u^2+u+1)

def spread (n u : ℕ) : Prop :=
  (∃ p q, atPrime n u p ∧ atPrime n u q ∧ p≠q ∧
    Odd (n.factorization p) ∧ p^3 ∣ (u^2+u+1) ∧
    ¬ n.factorization p ∣ n.factorization q) ∧
  ∀ k : ℕ, 2≤k → ∃ p, atPrime n u p ∧ ¬ k ∣ n.factorization p

theorem misses {n u k : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hpow : ∀ m : ℕ, u^2+u+1 ≠ m^k ∧ u^2+u+1 ≠ 3*m^k) :
    ∃ p, atPrime n u p ∧ ¬ k ∣ n.factorization p := by
  obtain ⟨p,hm,h3,hk⟩ := primitive_exponent hpow
  obtain ⟨hp,hd,hpos⟩ := Nat.mem_primeFactors.mp hm
  have hu : 1<u := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 3
    rw [one_pow] at this
    omega
  have en : n=(u-1)*(u^2+u+1) := by
    apply Nat.add_right_cancel (m:=1)
    rw [he]
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hu.le
    rw [hr,show 1+r-1=r by omega]
    ring
  obtain ⟨hnp,hmod⟩ := Factor366.primitive hu hp h3 hd
  have hl : 7 ≤ p := by
    have h4 : p ≠ 4 := fun z => (by decide : ¬ Nat.Prime 4) (z ▸ hp)
    have h2 := hp.two_le
    omega
  have e : n.factorization p=(u^2+u+1).factorization p := by
    rw [en,Nat.factorization_mul (by omega) hpos,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnp,zero_add]
  have div : p ∣ n := by rw [en]; exact dvd_mul_of_dvd_right hd _
  have h2 := hf p (Nat.mem_primeFactors.mpr ⟨hp,div,hn.ne'⟩)
  rw [hp.pow_dvd_iff_le_factorization hn.ne',e] at h2
  exact ⟨p,⟨hp,hl,hmod,hnp,e,(hp.pow_dvd_iff_le_factorization hpos).mpr h2⟩,
    by rwa [e]⟩

theorem spread_of {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hpow : ∀ (k m : ℕ), 2≤k → u^2+u+1 ≠ m^k ∧ u^2+u+1 ≠ 3*m^k) :
    spread n u := by
  have all (k : ℕ) (hk : 2≤k) := misses hn hf he (fun m => hpow k m hk)
  refine ⟨?_,all⟩
  obtain ⟨p,hp,hl,hm,hnp,hval,ho,h3⟩ := Factor366.all_cubes hn hf he
  have h2 : p^2 ∣ (u^2+u+1) := (pow_dvd_pow p (by decide : 2≤3)).trans h3
  have hi := (hp.pow_dvd_iff_le_factorization (by omega : u^2+u+1≠0)).mp h2
  rw [← hval] at hi
  obtain ⟨q,hq,hneq⟩ := all (n.factorization p) hi
  exact ⟨p,q,⟨hp,hl,hm,hnp,hval,h2⟩,hq,fun e => hneq (by rw [e]),ho,h3,hneq⟩

end Odd366
#print axioms Odd366.misses
#print axioms Odd366.spread_of
