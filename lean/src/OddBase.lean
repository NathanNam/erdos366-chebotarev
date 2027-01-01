import OddPowers

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

variable {u n : ℕ}

theorem pred_factor (hu : 1<u) (he : n+1=u^3) :
    n=(u-1)*(u^2+u+1) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hu.le
  apply Nat.add_right_cancel (m:=1)
  rw [he,hx,show 1+x-1=x by omega]
  ring

theorem odd_in_pred (hi : (2^150+1)^3<u^3) (hb : u^3<2^456) (hc : Nat.Coprime u 6) :
    2 ∣ u-1 ∧ ∃ r, Nat.Prime r ∧ r≠2 ∧ r ∣ u-1 := by
  have hu : 2^150+1 < u := by
    by_contra! h
    exact hi.not_ge (Nat.pow_le_pow_left h 3)
  have h2 : ¬ 2 ∣ u :=
    Nat.prime_two.coprime_iff_not_dvd.mp (hc.symm.coprime_dvd_left (by decide))
  have h3 : ¬ 3 ∣ u :=
    Nat.prime_three.coprime_iff_not_dvd.mp (hc.symm.coprime_dvd_left (by decide))
  have hd : 2 ∣ u-1 := by omega
  refine ⟨hd,?_⟩
  by_contra! bad
  have hs : (u-1).primeFactors = {2} := by
    ext p
    rw [Finset.mem_singleton,Nat.mem_primeFactors]
    exact ⟨fun ⟨hp,hd',_⟩ => by_contra fun ne => bad p hp ne hd',
      fun e => by subst p;exact ⟨Nat.prime_two,hd,by omega⟩⟩
  let m := (u-1).factorization 2
  have hm : u-1=2^m := by
    have ht := Nat.prod_primeFactors_pow_factorization (show u-1≠0 by omega)
    rwa [hs, Finset.prod_singleton] at ht
  have hl : 151 ≤ m := by
    by_contra! h
    have z := Nat.pow_le_pow_right (by decide : 0<2) (show m≤150 by omega)
    omega
  have ht : m < 152 := by
    by_contra! h
    have z := Nat.pow_le_pow_right (by decide : 0<2) h
    have z' := Nat.pow_le_pow_left (show 2^152 ≤ u by omega) 3
    exact hb.not_ge ((by decide : (2:ℕ)^456≤(2^152)^3).trans z')
  rw [show m=151 by omega] at hm
  exact h3 (by rw [show u=2^151+1 by omega]; decide)

end Odd366
#print axioms Odd366.pred_factor
#print axioms Odd366.odd_in_pred
