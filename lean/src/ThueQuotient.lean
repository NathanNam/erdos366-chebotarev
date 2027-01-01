import OddGen

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- In coordinates, dividing the element of norm Q by the one of norm M.
Write the quotient as (−s)+(−r−s)ω. -/
theorem quotient {u M N A B : ℤ} (hM : 0<M) (hQ : u^2+u+1=N*M)
    (hn : A^2-A*B+B^2=M) (hd : M ∣ A+u*B) :
    ∃ r s : ℤ, r^2+r*s+s^2=N ∧ r*A+s*B=1 := by
  obtain ⟨r,hr⟩ := hd
  let s := N*B-(u+1)*r
  have hs : B-A-u*A=M*s := by
    unfold s
    linear_combination B*hQ - (u+1)*hr
  refine ⟨r,s,?_,?_⟩
  · apply mul_left_cancel₀ (pow_pos hM 2).ne'
    calc
      M^2*(r^2+r*s+s^2) = (M*r)^2+(M*r)*(M*s)+(M*s)^2 := by ring
      _ = (u^2+u+1)*(A^2-A*B+B^2) := by rw [←hr,←hs]; ring
      _ = M^2*N := by rw [hQ,hn]; ring
  · apply mul_left_cancel₀ hM.ne'
    linear_combination hn - A*hr - B*hs

/-- Retain the full cofactor, including a possible factor of three, in N. -/
theorem raw {u m N : ℤ} (hu : 1<u) (hm : 1<m) (eq : u^2+u+1=N*m^3) :
    ∃ r s x y : ℤ, r^2+r*s+s^2=N ∧ x^2-x*y+y^2=m ∧
      r*(x^3+y^3-3*x*y^2)+3*s*x*y*(x-y)=1 := by
  have hodd : ¬ (2:ℤ) ∣ m := by
    rintro ⟨r,rfl⟩
    obtain ⟨i,rfl|rfl⟩ : ∃ i : ℤ, u=2*i ∨ u=2*i+1 := ⟨u/2,by omega⟩
    all_goals ring_nf at eq
    all_goals omega
  obtain ⟨x,y,hxy,hD⟩ := Odd366.norm_gen hu hm hodd
    (by rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self m (by decide : 3≠0)) _)
  let A := x^3+y^3-3*x*y^2
  let B := 3*x*y*(x-y)
  have hn : A^2-A*B+B^2=m^3 := by
    rw [←hxy]
    unfold A B
    ring
  have hd : m^3 ∣ A+u*B := by
    have h : m^3 ∣ (x+u*y)^3 := pow_dvd_pow_of_dvd hD 3
    rw [show A+u*B=(x+u*y)^3-(u^2+u+1)*(3*x*y^2+(u-1)*y^3) by unfold A B;ring,eq]
    exact dvd_sub h (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨r,s,h,he⟩ := quotient (pow_pos (by omega : 0<m) 3) eq hn hd
  refine ⟨r,s,x,y,h,hxy,?_⟩
  unfold A B at he
  linear_combination he

end Thue366
#print axioms Thue366.quotient
#print axioms Thue366.raw
