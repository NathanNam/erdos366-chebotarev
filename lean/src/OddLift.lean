import OddGen
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace Odd366

set_option autoImplicit false
set_option maxHeartbeats 1400000

abbrev E := QuadraticAlgebra ℤ (-1) (-1)

theorem norm_E (z : E) : z.norm = z.re^2-z.re*z.im+z.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- Evaluation at u respects powers modulo the defining polynomial of ω. -/
theorem eval_power (u : ℤ) (z : E) (p : ℕ) :
    u^2+u+1 ∣ (z.re+u*z.im)^p - ((z^p).re+u*(z^p).im) := by
  induction p with
  | zero =>
    simp only [pow_zero,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,mul_zero,add_zero,
      sub_self,dvd_zero]
  | succ p ih =>
    rw [pow_succ _ p,pow_succ z p,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    obtain ⟨k,hk⟩ := ih
    refine ⟨k*(z.re+u*z.im)+(z^p).im*z.im,?_⟩
    linear_combination (z.re+u*z.im)*hk

/-- A norm representation whose powers keep the specified divisibility. -/
theorem lift_power {u m : ℤ} {p : ℕ} (hu : 1<u) (hm : 1<m) (hodd : ¬(2:ℤ)∣m)
    (hd : m ∣ u^2+u+1) (hQ : m^p ∣ u^2+u+1) :
    ∃ z : E, let w := z^p; z.re^2-z.re*z.im+z.im^2=m ∧ w.re^2-w.re*w.im+w.im^2=m^p ∧ m^p ∣ w.re+u*w.im := by
  obtain ⟨a,b,hn,hz⟩ := norm_gen hu hm hodd hd
  let z : E := ⟨a,b⟩
  refine ⟨z,hn,?_,?_⟩
  · have h : z.norm=m := (norm_E z).trans hn
    rw [← norm_E,map_pow,h]
  · have h : m^p ∣ (z.re+u*z.im)^p := pow_dvd_pow_of_dvd hz p
    have hv := dvd_sub h (hQ.trans (eval_power u z p))
    rwa [sub_sub_cancel] at hv

end Odd366

#print axioms Odd366.norm_E
#print axioms Odd366.eval_power
#print axioms Odd366.lift_power
