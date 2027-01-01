import FactorPell

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

theorem odd_factor {N : ℕ} (hpos : 0<N) (h : ∀ k : ℕ, N ≠ k^2 ∧ N ≠ 3*k^2) :
    ∃ p : ℕ, Nat.Prime p ∧ p≠3 ∧ ¬ Even (N.factorization p) := by
  by_contra! bad
  by_cases he : Even (N.factorization 3)
  · have hs : IsSquare N := Nat.isSquare_iff_even_factorization.mpr (by
      intro p hp
      by_cases h3 : p=3
      · rwa [h3]
      exact bad p hp h3)
    obtain ⟨k,hk⟩ := hs
    exact (h k).1 (by simpa only [pow_two] using hk)
  have hs : IsSquare (3*N) := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    rw [Nat.factorization_mul (by decide) hpos.ne',Finsupp.add_apply]
    by_cases h3 : p=3
    · subst p
      rw [Nat.prime_three.factorization_self,Nat.even_iff]
      rw [Nat.even_iff] at he
      omega
    have nd : ¬p ∣ 3 := fun z => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp z)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
    exact bad p hp h3
  obtain ⟨k,hk⟩ := hs
  have h3 : 3 ∣ k := Nat.prime_three.dvd_of_dvd_pow (n:=2) (by rw [pow_two,← hk]; exact dvd_mul_right _ _)
  obtain ⟨l,rfl⟩ := h3
  apply (h l).2
  nlinarith only [hk]

theorem primitive {p u : ℕ} (hu : 1<u) (hp : Nat.Prime p) (h3 : p≠3)
    (hd : p ∣ u^2+u+1) : ¬p ∣ u-1 ∧ p%3=1 := by
  have ne : ¬ u ≡ 1 [MOD p] := by
    intro h
    have x : u^2+u+1 ≡ 3 [MOD p] := by
      simpa using ((h.pow 2).add h).add (Nat.ModEq.refl 1)
    have y : p ∣ 3 := (Nat.modEq_zero_iff_dvd.mp (x.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp y)
  have h0 : u^3 ≡ 1 [MOD p] := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by have := Nat.pow_le_pow_left hu.le 3; omega)]
    have e : u^3-1=(u-1)*(u^2+u+1) := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hu.le
      rw [hr,show 1+r-1=r by omega]; ring_nf; omega
    rw [e]; exact dvd_mul_of_dvd_right hd _
  have u0 : Nat.Coprime u p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro x
    have k := h0.symm.trans (Nat.modEq_zero_iff_dvd.mpr (x.trans (dvd_pow_self u (by decide : (3:ℕ)≠0))))
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp k)
  refine ⟨fun h => ne (((Nat.modEq_iff_dvd' hu.le).mpr h).symm),?_⟩
  have hn : ¬3 ∣ p := fun z => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp z).symm
  by_contra h
  have hv := Nat.ModEq.pow_card_sub_one_eq_one hp u0
  rw [show p-1=3*(p/3)+1 by omega,pow_succ,pow_mul] at hv
  have v := (h0.pow (p/3)).mul (Nat.ModEq.refl u)
  rw [one_pow,one_mul] at v
  exact ne (v.symm.trans hv)

end
end Factor366
#print axioms Factor366.odd_factor
#print axioms Factor366.primitive
