import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos366.AlphabetVolume
open Real
set_option autoImplicit false

/-- A one-step form of the factorial bound, from the tangent line to exp. -/
theorem one_step (k : ℕ) :
    (k : ℝ)^(k+1) * exp 1 ≤ ((k:ℝ)+1)^(k+1) := by
  have h : (0:ℝ) < k+1 := by positivity
  have a : (k:ℝ) ≤ ((k:ℝ)+1)*exp (-1/((k:ℝ)+1)) := by
    have t := mul_le_mul_of_nonneg_left (add_one_le_exp (-1/((k:ℝ)+1))) h.le
    convert t using 1
    field_simp
    ring
  have z := pow_le_pow_left₀ (Nat.cast_nonneg _) a (k+1)
  rw [mul_pow, ← exp_nat_mul, show (↑(k+1:ℕ):ℝ)*(-1/((k:ℝ)+1)) = -1 by
    rw [Nat.cast_add,Nat.cast_one]
    field_simp] at z
  rwa [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at z

/-- The dimension is 2k. A logarithmic loss 1 + log k suffices here. -/
theorem factorial_bound (k : ℕ) (hk : 0 < k) :
    (k.factorial:ℝ) * exp k ≤ exp 1 * k * (k:ℝ)^k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,exp_add]
    calc
      _ = ((k:ℝ)+1) * ((k.factorial:ℝ) * exp k) * exp 1 := by ring
      _ ≤ ((k:ℝ)+1) * (exp 1 * k * (k:ℝ)^k) * exp 1 := by gcongr
      _ = exp 1 * ((k:ℝ)+1) * ((k:ℝ)^(k+1) * exp 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_step k) (by positivity)

/-- Shrinking the radius by a fraction y loses at most a factor two in volume. -/
theorem shrink (k : ℕ) (y : ℝ) (hy : y ≤ 1) (loss : 2*(k:ℝ)*y ≤ 1/2) :
    1 ≤ 2*(1-y)^(2*k) := by
  have a := one_add_mul_le_pow (a := -y) (by linarith) (2*k)
  rw [← sub_eq_add_neg, Nat.cast_mul, Nat.cast_ofNat] at a
  linarith

/-- From the volume inequality for a covered inner ball to the exact required
candidate count. Here P is the circle constant, D is the log root discriminant,
w is the extra-digit width, z the radius allowance, and y the shrink fraction.
The elementary factorial bound suffices in real dimension 2k. -/
theorem count_from_inner_ball (k N : ℕ) (hk : 0 < k)
    (P R D w z y t : ℝ) (hp : 0 < P) (hy : y ≤ 1) (loss : 2*(k:ℝ)*y ≤ 1/2)
    (radius : P * R^2 * exp 1 = (k:ℝ) * exp (2*w + D + 2*z))
    (volume : P^k * (R*(1-y))^(2*k) ≤ (N:ℝ)*exp (k*D)*k.factorial)
    (margin : log (2*(k:ℝ)) + 1 + t ≤ 2*(k:ℝ)*z) :
    exp (2*(k:ℝ)*w) * exp t ≤ N := by
  have s := shrink k y hy loss
  have a : (P * R^2)^k ≤ 2*((N:ℝ)*exp (k*D)*k.factorial) := by
    calc
      _ = (P * R^2)^k * 1 := (mul_one _).symm
      _ ≤ (P * R^2)^k * (2*(1-y)^(2*k)) :=
        mul_le_mul_of_nonneg_left s (by positivity)
      _ = 2*(P^k * (R*(1-y))^(2*k)) := by
        rw [mul_pow,mul_pow,pow_mul]
        ring
      _ ≤ _ := by gcongr
  have m : 2*(k:ℝ)*exp 1*exp t ≤ exp (2*(k:ℝ)*z) := by
    have h := Real.exp_le_exp.mpr margin
    rwa [exp_add,exp_add,exp_log (by positivity : 0 < 2*(k:ℝ))] at h
  have u : (P * R^2 * exp 1)^k =
      (k:ℝ)^k * (exp (2*(k:ℝ)*w) * exp (k*D) * exp (2*(k:ℝ)*z)) := by
    rw [radius,mul_pow,← exp_nat_mul,← exp_add,← exp_add]
    congr 2
    ring
  apply le_of_mul_le_mul_right _ (by positivity :
     0 < 2 * (exp ((k:ℝ)*D) * (exp 1 * k * (k:ℝ)^k)))
  calc
    _ = (k:ℝ)^k * (exp (2*(k:ℝ)*w) * exp (k*D) * (2*(k:ℝ)*exp 1*exp t)) := by ring
    _ ≤ (k:ℝ)^k * (exp (2*(k:ℝ)*w) * exp (k*D) * exp (2*(k:ℝ)*z)) := by gcongr
    _ = (P * R^2 * exp 1)^k := u.symm
    _ = (P * R^2)^k * (exp 1)^k := mul_pow _ _ _
    _ ≤ 2*((N:ℝ)*exp (k*D)*k.factorial) * (exp 1)^k := by gcongr
    _ = 2*((N:ℝ)*exp (k*D)) * ((k.factorial:ℝ) * exp k) := by
      rw [← exp_nat_mul,mul_one]
      ring
    _ ≤ 2*((N:ℝ)*exp (k*D)) * (exp 1 * k * (k:ℝ)^k) :=
      mul_le_mul_of_nonneg_left (factorial_bound k hk) (by positivity)
    _ = _ := by ring

end Erdos366.AlphabetVolume
#print axioms Erdos366.AlphabetVolume.one_step
#print axioms Erdos366.AlphabetVolume.factorial_bound
#print axioms Erdos366.AlphabetVolume.shrink
#print axioms Erdos366.AlphabetVolume.count_from_inner_ball
