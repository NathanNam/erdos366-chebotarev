import ClassReduction
import NormCube

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000


theorem sq_mod (z : ℤ) : z^2 % 8=0 ∨ z^2 % 8=1 ∨ z^2 % 8=4 := by
  rw [pow_two,Int.mul_emod]
  have k : z%8=0 ∨ z%8=1 ∨ z%8=2 ∨ z%8=3 ∨ z%8=4 ∨ z%8=5 ∨ z%8=6 ∨ z%8=7 := by omega
  rcases k with e|e|e|e|e|e|e|e <;> rw [e] <;> decide

theorem norm_vector {u h : ℤ} (hu : 1<u) (he : 1+3*h^2=u^3) :
    ∃ x y : ℤ, x^2+3*y^2=u ∧ u ∣ y-h*x := by
  have ho : u % 2 = 1 := by
    by_contra! heven
    have hu2 : u%2=0 := by omega
    have hz : 8 ∣ u^3 := by
      obtain ⟨k,hk⟩ := (Int.dvd_iff_emod_eq_zero).mpr hu2
      exact ⟨k^3,by rw [hk]; ring⟩
    have := sq_mod h
    omega
  obtain ⟨x,m,e⟩ := form_small (u^2) (3*h) (3*u)
    (sq_pos_of_ne_zero (by omega)) (by linear_combination -3*he)
  let y := h*x+u*m
  have k : x^2+3*y^2 = u * (u^2*x^2+2*(3*h)*x*m+3*u*m^2) := by
    unfold y
    linear_combination x^2*he
  rcases e with e|e
  · refine ⟨x,y,?_,m,?_⟩
    · rwa [e,mul_one] at k
    · unfold y; ring
  rw [e] at k
  have hx := sq_mod x
  have hy := sq_mod y
  omega

theorem no_cube {u h : ℤ} (hu : 1<u) : 1+3*h^2≠u^3 := by
  intro he
  obtain ⟨x,y,hx,hy⟩ := norm_vector hu he
  exact norm_cube_impossible hu he hx hy

end
end Class366
#print axioms Class366.sq_mod
#print axioms Class366.norm_vector
#print axioms Class366.no_cube
