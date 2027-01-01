import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
set_option autoImplicit false

variable {p : Nat.Primes} {z : PadicAlgCl p.val}

/-- An integral factor of a unit with integral cofactor is a unit. -/
private theorem unit_left {x y : PadicAlgCl p.val} (hx : VBound p.val x 0)
    (hy : VBound p.val y 0) (h : VExact p.val (x*y) 0) : VExact p.val x 0 := by
  refine le_antisymm hx ?_
  rw [← h, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [VBound] using hy)

/-- Modulo the maximal ideal the coefficient is twice a square root of -1.
It therefore avoids every rational integer in residue characteristic 3. -/
theorem unit_c (hp : p.val = 3) (hz : VExact p.val z 0)
    (hr : VBound p.val (z^2+1) (1/3)) (k : ℕ) :
    VExact p.val (z^2*(1-z)^2 - (k : PadicAlgCl p.val)) 0 := by
  have hk : ¬ p.val ∣ k^2 + 4 := by
    rw [hp, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h|h|h <;> rw [h] <;> decide
  have hk' : VExact p.val ((k : PadicAlgCl p.val)^2 + 4) 0 := by
    have e := VExact.natCast (p:=p.val) (show k^2+4 ≠ 0 by positivity)
    rw [padicValNat.eq_zero_of_not_dvd hk] at e
    simpa using e
  have h2 : VBound p.val (2*z) 0 := by
    simpa using (VBound.natCast 2).mul hz.bound
  have h4 : VBound p.val (4*(z^2+1)) (1/3) := by
    simpa using (VBound.natCast 4).mul hr
  have hunit : VExact p.val (2*z - (k : PadicAlgCl p.val)) 0 := by
    apply unit_left (h2.sub (VBound.natCast k)) (h2.add (VBound.natCast k))
    rw [show (2*z - (k : PadicAlgCl p.val))*(2*z + k) =
      -((k : PadicAlgCl p.val)^2 + 4) + 4*(z^2+1) by ring]
    exact hk'.neg.add_of_lt h4 (by norm_num)
  have hsq : VBound p.val (z^2) 0 := by simpa using hz.bound.pow 2
  rw [show z^2*(1-z)^2 - (k : PadicAlgCl p.val) =
    (2*z - k) + (z^2+1)*(z^2-2*z) by ring]
  exact hunit.add_of_lt (hr.mul (hsq.sub h2)) (by norm_num)

theorem unit_A (hp : p.val = 3) (hz : VExact p.val z 0)
    (hr : VBound p.val (z^2+1) (1/3)) : VExact p.val (1-z) 0 := by
  have hc := unit_c hp hz hr 0
  rw [Nat.cast_zero, sub_zero, mul_comm] at hc
  have hs : VExact p.val ((1-z)^2) 0 :=
    unit_left (by simpa using (VExact.one.bound.sub hz.bound).pow 2)
      (by simpa using hz.bound.pow 2) hc
  simpa using hs.of_pow (by decide)

end Full366

#print axioms Full366.unit_c
#print axioms Full366.unit_A
