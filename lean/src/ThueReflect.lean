import ThueExtract

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Conjugation swaps the two coefficient choices, up to an overall sign. -/
theorem reflect_form {u m N : ℤ} (hu : 1<u) (hm : 1<m) (eq : u^2+u+1=N*m^3) :
    ∃ r s x y : ℤ, 0<r ∧ r^2+r*s+s^2=N ∧ 0≤x ∧ x≤y ∧ x^2-x*y+y^2=m ∧
      |r*(x^3+y^3-3*x*y^2)+3*s*x*y*(x-y)|=1 ∧ -r≤2*s := by
  obtain ⟨r,s,x,y,hr,hN,hx,hxy,hm',hf⟩ := reduce_form hu hm eq
  rcases le_total (-r) (2*s) with h|h
  · exact ⟨r,s,x,y,hr,hN,hx,hxy,hm',hf,h⟩
  refine ⟨r,-r-s,y-x,y,hr,?_,by omega,by omega,?_,?_,by omega⟩
  · rw [←hN]
    ring
  · rw [←hm']
    ring
  · rw [show r*((y-x)^3+y^3-3*(y-x)*y^2)+3*(-r-s)*(y-x)*y*(y-x-y)=
        -(r*(x^3+y^3-3*x*y^2)+3*s*x*y*(x-y)) by ring,abs_neg,hf]

theorem primitivity {r s x y : ℤ}
    (hf : |r*(x^3+y^3-3*x*y^2)+3*s*x*y*(x-y)|=1) :
    ¬3 ∣ r ∧ Int.gcd r s=1 := by
  let A := x^3+y^3-3*x*y^2
  let B := 3*x*y*(x-y)
  have he : |r*A+s*B|=1 := by
    rw [show s*B=3*s*x*y*(x-y) by unfold B;ring]
    exact hf
  have hd : ∀ p : ℤ, p ∣ r → p ∣ s*B → p ∣ 1 := by
    intro p h1 h2
    rw [←he]
    have hv := dvd_add (dvd_mul_of_dvd_left h1 A) h2
    rcases le_total (r*A+s*B) 0 with h|h
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr hv
    · rw [abs_of_nonneg h]
      exact hv
  constructor
  · intro h
    have := hd 3 h ⟨s*x*y*(x-y),by unfold B;ring⟩
    omega
  rw [← Nat.dvd_one]
  have : (Int.gcd r s : ℤ) ∣ 1 :=
    hd _ (Int.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  exact_mod_cast this

theorem normalized {u m b c : ℕ} (hu : 1<u) (hm : 1<m) (_hc : c=1 ∨ c=3) (eq : u^2+u+1=c*b*m^3) :
    ∃ r s x y : ℤ, 0<r ∧ -r≤2*s ∧ ¬(3:ℤ) ∣ r ∧ Int.gcd r s=1 ∧ r^2+r*s+s^2=c*b ∧ 0≤x ∧ x≤y ∧ x^2-x*y+y^2=m ∧
      |r*(x^3+y^3-3*x*y^2)+3*s*x*y*(x-y)|=1 := by
  obtain ⟨r,s,x,y,hr,hN,hx,hxy,hn,hf,hs⟩ :=
    reflect_form (u:=(u:ℤ)) (m:=(m:ℤ)) (N:=(c:ℤ)*b) (by omega) (by omega) (by exact_mod_cast eq)
  exact ⟨r,s,x,y,hr,hs,(primitivity hf).1,(primitivity hf).2,hN,hx,hxy,hn,hf⟩

end Thue366
#print axioms Thue366.reflect_form
#print axioms Thue366.primitivity
#print axioms Thue366.normalized
