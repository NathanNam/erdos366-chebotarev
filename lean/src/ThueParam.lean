import ThueCofactor

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Factor r−sω into an element of norm c and the square of an element
    of norm t by a common congruence modulo t². -/
theorem param {r s c t : ℤ} (ht : 1<t) (ho : ¬(2:ℤ) ∣ t)
    (hg : Int.gcd r s=1) (hn : r^2+r*s+s^2=c*t^2) :
    ∃ a b e f : ℤ, a^2-a*b+b^2=t ∧ e^2-e*f+f^2=c ∧
      r=e*(a^2-b^2)-f*(2*a*b-b^2) ∧ s= -e*(2*a*b-b^2)-f*(a^2-b^2)+f*(2*a*b-b^2) := by
  obtain ⟨u,hu,h1,h2⟩ := residue (by nlinarith : 1<t^2) hg hn
  obtain ⟨a,b,ha,hb⟩ := Odd366.norm_gen hu ht ho
    ((dvd_pow_self t (by decide : 2≠0)).trans h2)
  let A := a^2-b^2
  let B := 2*a*b-b^2
  have hA : A^2-A*B+B^2=t^2 := by
    rw [←ha]
    unfold A B
    ring
  have hB : t^2 ∣ A+u*B := by
    rw [show A+u*B=(a+u*b)^2-(u^2+u+1)*b^2 by unfold A B;ring]
    exact dvd_sub (pow_dvd_pow_of_dvd hb 2) (dvd_mul_of_dvd_left h2 _)
  obtain ⟨e,f,he,hr,hs⟩ := cofactor (by nlinarith : 0<t^2) hn hA h1 hB h2
  exact ⟨a,b,e,f,ha,he,hr,hs⟩

end Thue366
#print axioms Thue366.param
