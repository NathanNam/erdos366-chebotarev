import ThueParam

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem sector {r s c t a b e f : ℤ} (hb : 0≤b)
    (hm : a^2-a*b+b^2=t) (hn : e^2-e*f+f^2=c)
    (hr : r=e*(a^2-b^2)-f*(2*a*b-b^2)) (hs : s= -e*(2*a*b-b^2)-f*(a^2-b^2)+f*(2*a*b-b^2)) :
    ∃ a b e f : ℤ, 0≤a ∧ a≤b ∧ a^2-a*b+b^2=t ∧ e^2-e*f+f^2=c ∧
      r=e*(a^2-b^2)-f*(2*a*b-b^2) ∧ s= -e*(2*a*b-b^2)-f*(a^2-b^2)+f*(2*a*b-b^2) := by
  rcases le_total a 0 with h|h
  · refine ⟨b,b-a,-f,e-f,hb,by omega,?_,?_,?_,?_⟩
    · rw [←hm];ring
    · rw [←hn];ring
    · rw [hr];ring
    · rw [hs];ring
  rcases le_total a b with v|v
  · exact ⟨a,b,e,f,h,v,hm,hn,hr,hs⟩
  refine ⟨a-b,a,f-e,-e,by omega,by omega,?_,?_,?_,?_⟩
  · rw [←hm];ring
  · rw [←hn];ring
  · rw [hr];ring
  · rw [hs];ring

/-- Rotate the norm-t element into the sector, compensating for the
    rotation in the norm-c element. -/
theorem sector_param {r s c t : ℤ} (ht : 1<t) (ho : ¬(2:ℤ) ∣ t)
    (hg : Int.gcd r s=1) (hn : r^2+r*s+s^2=c*t^2) :
    ∃ a b e f : ℤ, 0≤a ∧ a≤b ∧ a^2-a*b+b^2=t ∧ e^2-e*f+f^2=c ∧
      r=e*(a^2-b^2)-f*(2*a*b-b^2) ∧ s= -e*(2*a*b-b^2)-f*(a^2-b^2)+f*(2*a*b-b^2) := by
  obtain ⟨a,b,e,f,ha,he,hr,hs⟩ := param ht ho hg hn
  rcases le_total 0 b with h|h
  · exact sector h ha he hr hs
  apply sector (a:=-a) (neg_nonneg.mpr h) _ he
  · rw [hr];ring
  · rw [hs];ring
  · rw [←ha];ring

end Thue366
#print axioms Thue366.sector_param
