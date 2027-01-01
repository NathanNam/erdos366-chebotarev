import OddBase

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Finset

theorem split_exponent (p e : ℕ) (h : 2 ≤ e) :
    p^e=(if e%2=1 then p else 1)^3 * (p^(e/2-e%2))^2 := by
  rw [← pow_mul]
  split
  · rw [← pow_add]
    exact congrArg (fun i => p^i) (by omega)
  · rw [one_pow,one_mul]
    exact congrArg (fun i => p^i) (by omega)

theorem unique_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
    fun p hp => (hs p hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne

/-- Move every odd valuation outside 3 into the squarefree cube factor. -/
theorem decompose {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    ∃ c d t : ℕ, (c=1 ∨ c=3) ∧ 0<d ∧ 0<t ∧ Squarefree d ∧
      (∀ p ∈ d.primeFactors, p%3=1) ∧ u^2+u+1=c*d^3*t^2 ∧
      (∀ p ∈ d.primeFactors, Odd (n.factorization p)) := by
  let a := u^2+u+1
  let s := a.primeFactors.erase 3
  let e := a.factorization
  let o := s.filter (fun p => e p % 2 = 1)
  let d := ∏ p ∈ o, p
  let t := ∏ p ∈ s, p^(e p / 2 - e p % 2)
  have ha : a ≠ 0 := by unfold a; omega
  have hu := Odd366.root_gt hn he
  have en : n=(u-1)*a := Odd366.pred_factor hu he
  have valid (p : ℕ) (h : p ∈ s) :
      Nat.Prime p ∧ p%3=1 ∧ n.factorization p=e p ∧ 2 ≤ e p := by
    obtain ⟨h3,hp⟩ := Finset.mem_erase.mp h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hnp,hmod⟩ := Factor366.primitive hu hp h3 hd
    have ev : n.factorization p=e p := by
      rw [en,Nat.factorization_mul (by omega) ha,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnp,zero_add]
    have div : p ∣ n := by rw [en]; exact dvd_mul_of_dvd_right hd _
    have h2 := hf p (Nat.mem_primeFactors.mpr ⟨hp,div,hn.ne'⟩)
    rw [hp.pow_dvd_iff_le_factorization hn.ne',ev] at h2
    exact ⟨hp,hmod,ev,h2⟩
  have op (p : ℕ) (h : p ∈ o) : Nat.Prime p := (valid p (mem_filter.mp h).1).1
  have factors : d.primeFactors = o := Nat.primeFactors_prod op
  have hprod : (∏ p ∈ s, p^e p) = d^3*t^2 := by
    unfold d o t
    rw [Finset.prod_filter,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => split_exponent p _ (valid p hp).2.2.2)
  have mult : ∃ c : ℕ, (c=1 ∨ c=3) ∧ a=c*d^3*t^2 := by
    have all := Nat.prod_primeFactors_pow_factorization ha
    by_cases h3 : 3 ∈ a.primeFactors
    · have lo : 1 ≤ a.factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization ha).mp
          (by simpa using (Nat.mem_primeFactors.mp h3).2.1)
      have one := le_antisymm (show a.factorization 3 ≤ 1 from Odd366.three_le_one u) lo
      rw [← Finset.mul_prod_erase _ _ h3,one,pow_one,hprod] at all
      exact ⟨3,Or.inr rfl,by rw [all,mul_assoc]⟩
    · have hs : s = a.primeFactors := Finset.erase_eq_of_notMem h3
      rw [hs] at hprod
      exact ⟨1,Or.inl rfl,by rw [one_mul];exact all.trans hprod⟩
  obtain ⟨c,hc,eq⟩ := mult
  refine ⟨c,d,t,hc, Finset.prod_pos (fun p hp => (op p hp).pos),
    Finset.prod_pos (fun p hp => pow_pos (valid p hp).1.pos _),
    unique_primes op, ?_,eq,?_⟩
  · rw [factors]
    exact fun p hp => (valid p (mem_filter.mp hp).1).2.1
  · rw [factors]
    intro p hp
    obtain ⟨hs,ho⟩ := mem_filter.mp hp
    rw [(valid p hs).2.2.1,Nat.odd_iff]
    exact ho

end Kernel366
#print axioms Kernel366.split_exponent
#print axioms Kernel366.unique_primes
#print axioms Kernel366.decompose
