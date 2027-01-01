import L62Natural

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

def sharp (q : Nat.Primes) (m : ℕ) (a : Tilt q) : ℂ_[q] :=
  ((iterateFrobeniusEquiv (Tilt q) q m).symm a).untilt

theorem sharp_norm (q : Nat.Primes) (m : ℕ) (a : Tilt q) : ‖sharp q m a‖ ≤ 1 :=
  ((iterateFrobeniusEquiv (Tilt q) q m).symm a).untilt.property

theorem sharp_power (q : Nat.Primes) (m : ℕ) (a : Tilt q) :
    sharp q m a ^ (q.val^m) = (a.untilt : ℂ_[q]) := by
  let e := iterateFrobeniusEquiv (Tilt q) q m
  have hr : (e.symm a) ^ (q.val ^ m) = a := e.apply_symm_apply a
  exact congrArg Subtype.val ((map_pow PreTilt.untilt (e.symm a) _).symm.trans
    (congrArg PreTilt.untilt hr))

theorem sharp_ne (q : Nat.Primes) (m : ℕ) {a : Tilt q} (ha : a ≠ 0) :
    sharp q m a ≠ 0 := by
  intro h
  have he := sharp_power q m a
  rw [h,zero_pow (pow_ne_zero _ q.prop.ne_zero)] at he
  exact bracket_ne_zero q ha ((prism q).T_zero_of (bracket_mem q a)
    ((theta_bracket q a).trans he.symm))

theorem sharp_height (q : Nat.Primes) (m : ℕ) (a : Tilt q) :
    nu q a = (q.val:ℝ)^m * (-Real.log ‖sharp q m a‖) := by
  rw [nu,← sharp_power q m a,norm_pow,Real.log_pow,Nat.cast_pow,mul_neg]

theorem height_nonneg (q : Nat.Primes) (a : Tilt q) : 0 ≤ nu q a := by
  rw [nu]
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) a.untilt.property)

end
end Erdos366.Columns
