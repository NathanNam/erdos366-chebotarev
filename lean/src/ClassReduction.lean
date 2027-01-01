import Price93

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000


/-- Choose a nearest integer quotient with either choice allowed at a tie. -/
theorem centered {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ q : ℤ, -a ≤ 2*(b-a*q) ∧ 2*(b-a*q) ≤ a := by
  have h := Int.emod_nonneg b ha.ne'
  have k := Int.emod_lt_of_pos b ha
  have e := Int.emod_add_mul_ediv b a
  by_cases u : 2*(b%a) ≤ a
  · exact ⟨b/a, by omega, by omega⟩
  refine ⟨b/a+1,?_⟩
  rw [mul_add,mul_one]
  omega

/-- Gauss reduction at determinant three, with integral middle half-coefficient. -/
theorem form_small (a b c : ℤ) (ha : 0<a) (hd : a*c-b^2=3) :
    ∃ x y : ℤ, a*x^2+2*b*x*y+c*y^2=1 ∨ a*x^2+2*b*x*y+c*y^2=2 := by
  by_cases hl : a≤2
  · refine ⟨1,0,?_⟩
    simp only [one_pow,zero_pow (by decide : 2≠0),mul_one,mul_zero,add_zero]
    omega
  obtain ⟨q,h0,h1⟩ := centered ha b
  let r := b-a*q
  let d := c-2*b*q+a*q^2
  have k : d*a-r^2=3 := by unfold d r; linear_combination hd
  have dp : 0 < d := by
    by_contra! dn
    nlinarith only [k,sq_nonneg r,mul_nonpos_of_nonpos_of_nonneg dn ha.le]
  have lt : d<a := by
    have m : 0 ≤ (a-2*r)*(a+2*r) :=
      mul_nonneg (by unfold r; omega) (by unfold r; omega)
    by_contra! hn
    nlinarith only [k,m,mul_le_mul_of_nonneg_right hn ha.le,
      mul_self_le_mul_self (by decide : (0:ℤ)≤3) (show (3:ℤ)≤a by omega)]
  obtain ⟨x,y,h⟩ := form_small d r a dp k
  refine ⟨y-q*x,x,?_⟩
  have e : a*(y-q*x)^2+2*b*(y-q*x)*x+c*x^2=d*x^2+2*r*x*y+a*y^2 := by
    unfold d r
    ring
  rwa [e]
termination_by a.toNat
decreasing_by omega

end
end Class366
#print axioms Class366.centered
#print axioms Class366.form_small
