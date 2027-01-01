import OddLimit
namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

variable {m p : ℕ}

/-- A residue with prime order s remains of order s at every prime
of m if it differs from one by a unit modulo m. -/
theorem cert_order (hp : Nat.Prime p) (hd : p ∣ m) (s a : ℕ)
    (hs : Nat.Prime s) (ha : 1 ≤ a) (hc : m.Coprime (a-1))
    (he : a^s % m = 1) : s ∣ p-1 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fact (Nat.Prime s) := ⟨hs⟩
  have hn : (a : ZMod p) ≠ 1 := by
    intro h
    have hz : (↑(a-1) : ZMod p) = 0 := by
      rw [Nat.cast_sub ha, h, Nat.cast_one, sub_self]
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact hp.ne_one ((hc.of_dvd_left hd).eq_one_of_dvd hdiv)
  have hpow : (a : ZMod p)^s = 1 := by
    have eq := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      ((Nat.mod_modEq (a^s) m).of_dvd hd)
    rwa [he, Nat.cast_one, Nat.cast_pow, eq_comm] at eq
  have hw : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow hs.ne_zero] at hpow
    exact zero_ne_one hpow
  have hx : orderOf (a : ZMod p) = s := by
    simpa using (orderOf_eq_prime_pow (p:=s) (n:=0) (x:=(a : ZMod p))
      (by simpa using hn) (by simpa using hpow))
  rw [← hx]
  exact ZMod.orderOf_dvd_card_sub_one hw

theorem first_lower (hp : Nat.Prime p) (hd : p ∣ 690845140450081) : 313973 ≤ p := by
  have a := cert_order hp hd 11 253730234254794 (by decide) (by decide) (by decide) (by decide)
  have b := cert_order hp hd 17 603115978200847 (by decide) (by decide) (by decide) (by decide)
  have c := cert_order hp hd 23 561147998597397 (by decide) (by decide) (by decide) (by decide)
  have d := cert_order hp hd 73 186940010884757 (by decide) (by decide) (by decide) (by decide)
  have ab := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) a b
  have cd := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) c d
  have all := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ab cd
  have h2 := hp.two_le
  exact (Nat.le_of_dvd (by omega) all).trans (Nat.sub_le _ _)

theorem second_lower (hp : Nat.Prime p) (hd : p ∣ 9494342272669) : 24541 ≤ p := by
  have a := cert_order hp hd 11 9430298633778 (by decide) (by decide) (by decide) (by decide)
  have b := cert_order hp hd 23 6478722541619 (by decide) (by decide) (by decide) (by decide)
  have c := cert_order hp hd 97 6104662578158 (by decide) (by decide) (by decide) (by decide)
  have ab := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) a b
  have all := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ab c
  have h2 := hp.two_le
  exact (Nat.le_of_dvd (by omega) all).trans (Nat.sub_le _ _)

end Kernel366
#print axioms Kernel366.cert_order
#print axioms Kernel366.first_lower
#print axioms Kernel366.second_lower
