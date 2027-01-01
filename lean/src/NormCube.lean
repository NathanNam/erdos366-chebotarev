import Price93

namespace Class366
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The imaginary coefficient of (1+h√-3)(x-y√-3)³ is a multiple of u³. -/
theorem norm_cube_div {u h x y : ℤ}
    (hc : 1 + 3*h^2 = u^3) (hd : u ∣ y-h*x) :
    u^3 ∣ h*(x*(x^2-9*y^2))-3*y*(x^2-y^2) := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨-2*h*x^3-3*x^2*u*k+3*k^3,?_⟩
  rw [show y = h*x+u*k by linarith only [hk]]
  calc
    _ = (1+3*h^2)*(-2*h*x^3-3*x^2*u*k)+3*u^3*k^3 := by ring
    _ = _ := by rw [hc]; ring

/-- The norm forces that imaginary coefficient to vanish. -/
theorem norm_cube_unit {u h A B : ℤ} (hu : 1<u)
    (hc : 1+3*h^2=u^3) (hn : A^2+3*B^2=u^3)
    (hd : u^3 ∣ h*A-B) : A^2=1 := by
  have hp : 0 < u := by omega
  have h3 : 0 < u^3 := by positivity
  have h6 : 0 < (u^3)^2 := by positivity
  have id : (A+3*h*B)^2 + 3*(h*A-B)^2 = (u^3)^2 := by
    calc
      _ = (1+3*h^2)*(A^2+3*B^2) := by ring
      _ = _ := by rw [hc,hn,pow_two (u^3)]
  obtain ⟨k,hk⟩ := hd
  have h0 : k=0 := by
    by_contra ne
    have kpos : 0 < k^2 := sq_pos_of_ne_zero ne
    have one : 1 ≤ k^2 := by omega
    rw [hk,mul_pow] at id
    have lo := mul_le_mul_of_nonneg_left one h6.le
    linarith only [id,lo,sq_nonneg (A+3*h*B),h6]
  rw [h0,mul_zero,sub_eq_zero] at hk
  apply mul_left_cancel₀ h3.ne'
  rw [mul_one]
  calc
    u^3*A^2 = (1+3*h^2)*A^2 := by rw [hc]
    _ = A^2+3*(h*A)^2 := by ring
    _ = u^3 := by rw [hk,hn]

/-- A cube of norm u³ with real part ±1 comes from a unit. -/
theorem norm_cube_real {x y : ℤ} (he : (x*(x^2-9*y^2))^2=1) :
    x^2+3*y^2=1 := by
  rw [mul_pow] at he
  have xpos : 0 < x^2 := by
    by_contra! h
    rw [le_antisymm h (sq_nonneg x),zero_mul] at he
    omega
  have zpos : 0 < (x^2-9*y^2)^2 := by
    by_contra! h
    rw [le_antisymm h (sq_nonneg _),mul_zero] at he
    omega
  have hlow : 1 ≤ (x^2-9*y^2)^2 := by omega
  have ub := mul_le_mul_of_nonneg_left hlow xpos.le
  rw [he,mul_one] at ub
  have one : x^2=1 := by omega
  rw [one,one_mul] at he
  have alt : (1-9*y^2) = 1 ∨ (1-9*y^2) = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [he,one_pow])
  omega

/-- A represented principal factor of determinant three obstructs a nontrivial cube. -/
theorem norm_cube_impossible {u h x y : ℤ} (hu : 1 < u)
    (hc : 1+3*h^2 = u^3) (hn : x^2+3*y^2=u) (hd : u ∣ y-h*x) : False := by
  have q : (x*(x^2-9*y^2))^2+3*(3*y*(x^2-y^2))^2=u^3 := by
    rw [← hn]
    ring
  have eq := norm_cube_real (norm_cube_unit hu hc q (norm_cube_div hc hd))
  omega

end Class366

#print axioms Class366.norm_cube_div
#print axioms Class366.norm_cube_unit
#print axioms Class366.norm_cube_real
#print axioms Class366.norm_cube_impossible
