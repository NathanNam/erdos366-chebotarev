import ThueResidue

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Divide r−sω by A+Bω when the two elements vanish at the same root
    modulo the norm M of the divisor. -/
theorem cofactor {r s c M A B u : ℤ} (hM : 0<M)
    (hr : r^2+r*s+s^2=c*M) (ha : A^2-A*B+B^2=M)
    (hu : M ∣ r-u*s) (hv : M ∣ A+u*B) (hw : M ∣ u^2+u+1) :
    ∃ e f : ℤ, e^2-e*f+f^2=c ∧ r=e*A-f*B ∧ s= -e*B-f*A+f*B := by
  have h1 : M ∣ (A-B)*r-s*B := by
    rw [show (A-B)*r-s*B=(A-B)*(r-u*s)+u*s*(A+u*B)-s*B*(u^2+u+1) by ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _))
      (dvd_mul_of_dvd_right hw _)
  have h2 : M ∣ -A*s-B*r := by
    rw [show -A*s-B*r= -s*(A+u*B)-B*(r-u*s) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hu _)
  obtain ⟨e,he⟩ := h1
  obtain ⟨f,hf⟩ := h2
  have e1 : r=e*A-f*B := by
    apply mul_left_cancel₀ hM.ne'
    linear_combination A*he-B*hf-r*ha
  have e2 : s= -e*B-f*A+f*B := by
    apply mul_left_cancel₀ hM.ne'
    linear_combination -B*he-(A-B)*hf-s*ha
  refine ⟨e,f,?_,e1,e2⟩
  apply mul_right_cancel₀ hM.ne'
  rw [←hr,e1,e2,←ha]
  ring

end Thue366
#print axioms Thue366.cofactor
