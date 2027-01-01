import MixedRigid

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real

open Weighted93
variable {a x y z : ℕ}

theorem units_floor (m i j k : ℕ) (hm : m=3*i+4*j+5*k) :
    60*i+115*j+164*k ≤ units m := by
  by_cases hl : m≤5
  · have a : j≤1 := by omega
    have b : k≤1 := by omega
    have c : i≤1 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;> subst m <;> decide
  unfold units
  split_ifs <;> omega

theorem strong_product (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (he : a=x^3*y^4*z^5) : x^60*y^115*z^164 ≤ mass a := by
  apply Nat.le_of_dvd (mass_pos _)
  apply (Nat.factorization_le_iff_dvd (show 0 < x^60*y^115*z^164 by positivity).ne'
    (mass_pos _).ne').mp
  intro p
  have eq : a.factorization p = 3*x.factorization p+4*y.factorization p+5*z.factorization p := by
    rw [he,Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  rw [mass_val,Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact units_floor _ _ _ _ eq

theorem joint_lower (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (he : a=x^3*y^4*z^5) (hw : weight a=x^6*y^11*z^16) :
    a^20*(y*z)^35 ≤ mass a ∧ weight a^10*(y*z)^4 ≤ mass a := by
  have k := strong_product hx hy hz he
  constructor
  · refine le_trans ?_ k
    rw [he]
    calc
      _ = x^60*y^115*z^135 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by decide))
  · refine le_trans ?_ k
    rw [hw]
    calc
      _ = x^60*y^114*z^164 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide)))

end
end Class366
#print axioms Class366.units_floor
#print axioms Class366.strong_product
#print axioms Class366.joint_lower
