import H57Penalty
import Mathlib.Data.Finsupp.Defs
import Mathlib.Analysis.Complex.Basic

namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Real

/-- Transferring the radius factor to the right avoids dividing by a
zero radius when k = 0. That factor is 0^0 = 1 at a zero index. -/
theorem scalar_radius (C : ℝ) (b k : ℕ) (hb : 2 ≤ b) (hk : k < b ^ 2) :
    exp (-(b : ℝ) * penalty C (k / (b : ℝ))) * (k.factorial : ℝ) *
      exp ((k : ℝ)/2) ≤
      (√(k : ℝ) / (exp C / √(b : ℝ)))^k * (exp 1 * (b : ℝ)) := by
  have hb' : 0 < (b : ℝ) := by
    exact_mod_cast (show 0 < b from lt_of_lt_of_le (by norm_num) hb)
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_right_comm, ← mul_assoc ((√(k : ℝ))^k)]
  exact penalty_bound_sharp C b k hb hk

variable {n : Type} [Fintype n] (C : ℝ) (b : ℕ) (hb : 2 ≤ b)
  (k : n →₀ ℕ) (hk : ∀ i, k i < b^2)

include hb hk in
theorem scalar_product :
    exp (-(b : ℝ) * ∑ i, penalty C (k i / (b : ℝ))) *
      ((∏ i, (k i).factorial : ℕ) : ℝ) * exp ((∑ i, (k i : ℝ))/2) ≤
      (∏ i, (√(k i : ℝ) / (exp C / √(b : ℝ))) ^ k i) *
        (exp 1 * (b : ℝ)) ^ Fintype.card n := by
  have hp := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => by positivity) (fun i _ => scalar_radius C b (k i) hb (hk i))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ] at hp
  rw [Finset.mul_sum,exp_sum,Nat.cast_prod,
    div_eq_mul_inv (∑ i, (k i : ℝ)) 2,Finset.sum_mul,exp_sum]
  simpa only [div_eq_mul_inv] using hp

include hb hk in
/-- Combine the Cauchy estimate with the penalty product in Spectral
4147–4159. The chosen radii include the initial scaling of variables. -/
theorem entry_bound (q : ℝ) (a : ℂ)
    (ha : ‖a‖ * (∏ i, (√(k i : ℝ) / (exp C / √(b : ℝ))) ^ k i) ≤
      exp (q + (∑ i, (k i : ℝ)) / 2)) :
    ‖(exp (-(b : ℝ) * ∑ i, penalty C (k i / (b : ℝ))) : ℂ) *
      (((∏ i, (k i).factorial : ℕ) : ℂ) * a)‖ ≤
      exp q * (exp 1 * (b : ℝ)) ^ Fintype.card n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    norm_mul,Complex.norm_natCast]
  let R := ∏ i, (√(k i : ℝ) / (exp C / √(b : ℝ))) ^ k i
  let A := exp (-(b : ℝ) * ∑ i, penalty C (k i / (b : ℝ)))
  let F := ((∏ i, (k i).factorial : ℕ) : ℝ)
  let D := (exp 1 * (b : ℝ)) ^ Fintype.card n
  let t := exp ((∑ i, (k i : ℝ))/2)
  have hr : 0 < R := by
    apply Finset.prod_pos
    intro i _
    rcases (k i).eq_zero_or_pos with h | h
    · rw [h,pow_zero]; exact zero_lt_one
    have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
    positivity
  rw [exp_add] at ha
  apply le_of_mul_le_mul_right _ hr
  calc
    A * (F * ‖a‖) * R = (‖a‖ * R) * (A * F) := by ring
    _ ≤ (exp q * t) * (A * F) := mul_le_mul_of_nonneg_right ha
      (mul_nonneg (exp_pos _).le (Nat.cast_nonneg _))
    _ = exp q * (A * F * t) := by ring
    _ ≤ exp q * (R * D) :=
      mul_le_mul_of_nonneg_left (scalar_product C b hb k hk) (exp_pos _).le
    _ = exp q * D * R := by ring

end
end Erdos366.Hermite
