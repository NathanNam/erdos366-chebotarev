import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTail366
noncomputable section
set_option autoImplicit false

/-- Inverting the cubic proxy derivative costs exactly two units when 3 is
a unit. The prime jet bound then follows from the Fontaine witness. -/
theorem prime_cube {p : Nat.Primes} {d : ℝ} (hp : 3 < p.val)
    (h : JBound ((p.val:PadicAlgCl p.val)^3) 3 d) : d ≤ 2 := by
  have hv : VExact p.val ((p.val:PadicAlgCl p.val)^3) 3 := by
    simpa using (VExact.self (p:=p.val)).pow 3
  have hu : VExact p.val ((3:ℕ):PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (by omega : p.val ≠ 3)] using
      (VExact.prime (p:=p.val) Nat.prime_three)
  have j := ((h.exact hv).mono (show (3:ℝ)-(3-d) ≤ d by linarith)).of_pow hu
  push_cast at j
  have r := Factor366.prime_max (p:=p) (j.bound.mono (by norm_num) le_rfl)
  linarith

/-- Removing the integer unit factor preserves any derivative precision
up to three, including the threshold needed for the cubic contradiction. -/
theorem exact_three {p : Nat.Primes} {d : ℝ} {a : ℕ} (hp : 3 < p.val)
    (ha : a.factorization p.val = 3) (h : JBound (a:PadicAlgCl p.val) 3 d) : d ≤ 2 := by
  have hn : a ≠ 0 := by intro h0; simp [h0] at ha
  obtain ⟨u,hu⟩ := (p.property.pow_dvd_iff_le_factorization hn).mpr ha.ge
  have hunit : ¬p.val ∣ u := by
    intro he
    have h4 : p.val^4 ∣ a := by
      rw [hu,pow_succ]
      exact Nat.mul_dvd_mul_left _ he
    have bad := (p.property.pow_dvd_iff_le_factorization hn).mp h4
    omega
  have j := unit_of_nat hunit
  rw [hu, Nat.cast_mul, Nat.cast_pow] at h
  have hc := h.div j
  rw [mul_div_cancel_right₀ _ j.val.ne, sub_zero] at hc
  have bound := prime_cube hp hc
  norm_num at bound
  exact bound

end
end Full366

#print axioms Full366.prime_cube
#print axioms Full366.exact_three
