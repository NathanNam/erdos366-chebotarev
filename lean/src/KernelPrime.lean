import KernelBounds
import KernelQuartic
import KernelOrient

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

variable {n u p c t : ℕ}

def PrimeTests (n u : ℕ) : Prop :=
  ∀ {p c t : ℕ}, Nat.Prime p → (c=1 ∨ c=3) → u^2+u+1=c*p^3*t^2 →
    4099 ≤ p ∧ (2^150 ≤ u → 65539 ≤ p) ∧
    (Sieve366.High (n+1) →
      ((c=1 ∧ p%12=7 ∧ IsSquare ((u:ZMod p)-1) ∧ ¬IsSquare ((u:ZMod p)^2-1)) ∨
       (c=3 ∧ p%12=1 ∧ ∃ x : ZMod p, x^4 = -3)))

theorem passes (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    PrimeTests n u := by
  intro p c t hp hc eq
  have hd : p^3 ∣ u^2+u+1 := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ne : p≠3 := by
    intro h
    subst p
    have := (Nat.prime_three.pow_dvd_iff_le_factorization
      (show u^2+u+1≠0 by omega)).mp hd
    have := Odd366.three_le_one u
    omega
  have h3 := (Factor366.primitive (Odd366.root_gt hn he) hp ne
    ((dvd_pow_self p (by decide : 3≠0)).trans hd)).2
  have h : ∀ r ∈ p.primeFactors, r%3=1 := by simpa [hp.primeFactors] using h3
  obtain ⟨ha,hb⟩ := size_kernel hn hf he hc hp.squarefree h eq
  refine ⟨ha,hb,fun hi => ?_⟩
  obtain ⟨_,_,hu,_⟩ := cube_interval hn hf he hi
  have h2 : ¬2 ∣ u := Nat.prime_two.coprime_iff_not_dvd.mp (hu.symm.coprime_dvd_left (by decide))
  have hnot : ¬3 ∣ u := Nat.prime_three.coprime_iff_not_dvd.mp (hu.symm.coprime_dvd_left (by decide))
  rcases hc with rfl|rfl
  · rw [one_mul] at eq
    have hm : u%3=2 := by
      by_contra! bad
      have hmod := congrArg (· % 3) eq
      rw [Nat.add_mod,Nat.add_mod (u^2),Nat.pow_mod u,show u%3=1 by omega] at hmod
      have hdiv : 3 ∣ p^3*t^2 := Nat.dvd_of_mod_eq_zero (by rw [← hmod])
      have ht := Nat.prime_three.dvd_of_dvd_pow
        ((Nat.prime_three.dvd_mul.mp hdiv).resolve_left
          (fun h0 => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
            (Nat.prime_three.dvd_of_dvd_pow h0)).symm))
      have h9 : 3^2 ∣ u^2+u+1 := eq.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht 2) _
      have := (Nat.prime_three.pow_dvd_iff_le_factorization
        (show u^2+u+1≠0 by omega)).mp h9
      have := Odd366.three_le_one u
      omega
    exact .inl ⟨rfl,orient hn hf he (by omega) hm hp eq⟩
  · exact .inr ⟨rfl,quartic hn hf he (by omega) hp eq⟩

end Kernel366
#print axioms Kernel366.passes
