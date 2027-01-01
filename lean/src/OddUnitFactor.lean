import OddLift

namespace Odd366

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Coefficients of w times the conjugate of v are multiples of M.
The shared congruence is enough, with no cancellation in the residue ring. -/
theorem associated {u M : ℤ} (hM : 0<M) (hQ : M ∣ u^2+u+1)
    (v w : E) (hv : v.norm=M) (hw : w.norm=M)
    (dv : M ∣ v.re+u*v.im) (dw : M ∣ w.re+u*w.im) :
    ∃ e : E, e.norm=1 ∧ e*v=w := by
  obtain ⟨s,hs⟩ := dw
  obtain ⟨t,ht⟩ := dv
  obtain ⟨q,hq⟩ := hQ
  let r := s*(v.re-v.im)-u*w.im*t+q*v.im*w.im
  let i := w.im*t-v.im*s
  have hr : M*r = (v.re-v.im)*w.re+v.im*w.im := by
    unfold r
    linear_combination -(v.re-v.im)*hs + u*w.im*ht - v.im*w.im*hq
  have hi : M*i = v.re*w.im-v.im*w.re := by
    unfold i
    linear_combination -w.im*ht+v.im*hs
  let e : E := ⟨r,i⟩
  have hv' : v.re^2-v.re*v.im+v.im^2=M := (norm_E v).symm.trans hv
  have he : e*v=w := by
    apply QuadraticAlgebra.ext
    · change r*v.re + (-1)*i*v.im=w.re
      apply mul_left_cancel₀ hM.ne'
      linear_combination v.re*hr-v.im*hi+w.re*hv'
    · change r*v.im + i*v.re + (-1)*i*v.im=w.im
      apply mul_left_cancel₀ hM.ne'
      linear_combination v.im*hr+(v.re-v.im)*hi+w.im*hv'
  refine ⟨e,?_,he⟩
  apply mul_right_cancel₀ hM.ne'
  rw [one_mul,← hv,← map_mul,he,hw,hv]

end Odd366

#print axioms Odd366.associated
