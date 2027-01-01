import ThueQuotient

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000

private def value (r s a b : ℤ) := r*(a^3+b^3-3*a*b^2)+3*s*a*b*(a-b)

private theorem wedge {r s a b : ℤ} (hb : 0≤b) :
    ∃ x y : ℤ, 0≤x ∧ x≤y ∧ x^2-x*y+y^2=a^2-a*b+b^2 ∧
      |value r s x y|=|value r s a b| := by
  rcases le_total a 0 with h|h
  · refine ⟨b,b-a,hb,by omega,by ring,?_⟩
    rw [show value r s b (b-a) = -value r s a b by unfold value;ring,abs_neg]
  rcases le_total a b with t|t
  · exact ⟨a,b,h,t,rfl,rfl⟩
  refine ⟨a-b,a,by omega,by omega,by ring,?_⟩
  rw [show value r s (a-b) a = -value r s a b by unfold value;ring,abs_neg]

private theorem rotate (r s a b : ℤ) :
    ∃ x y : ℤ, 0≤x ∧ x≤y ∧ x^2-x*y+y^2=a^2-a*b+b^2 ∧
      |value r s x y|=|value r s a b| := by
  rcases le_total 0 b with h|h
  · exact wedge h
  obtain ⟨x,y,hx,hxy,he,hg⟩ := wedge (r:=r) (s:=s) (a:=-a) (neg_nonneg.mpr h)
  rw [show value r s (-a) (-b) = -value r s a b by unfold value;ring,abs_neg] at hg
  refine ⟨x,y,hx,hxy,he.trans ?_,hg⟩
  ring

/-- The cofactor can be arbitrary. Rotating the representation of m puts it
    in a fixed sector and changing the coefficient signs makes r positive. -/
theorem reduce_form {u m N : ℤ} (hu : 1<u) (hm : 1<m) (eq : u^2+u+1=N*m^3) :
    ∃ r s x y : ℤ, 0<r ∧ r^2+r*s+s^2=N ∧ 0≤x ∧ x≤y ∧ x^2-x*y+y^2=m ∧
      |r*(x^3+y^3-3*x*y^2)+3*s*x*y*(x-y)|=1 := by
  obtain ⟨r,s,a,b,hr,ha,hf⟩ := raw hu hm eq
  have hne : r≠0 := by
    intro h
    have h3 : (3:ℤ) ∣ 1 := by
      refine ⟨s*a*b*(a-b),?_⟩
      rw [h] at hf
      linear_combination -hf
    omega
  obtain ⟨x,y,hx,hxy,he,hg⟩ := rotate r s a b
  change value r s a b=1 at hf
  rw [hf,abs_one] at hg
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨-r,-s,x,y,by omega,?_,hx,hxy,he.trans ha,?_⟩
    · rw [←hr];ring
    · change |value (-r) (-s) x y|=1
      rw [show value (-r) (-s) x y = -value r s x y by unfold value;ring,abs_neg,hg]
  · exact ⟨r,s,x,y,h,hr,hx,hxy,he.trans ha,hg⟩

theorem extract {u m b c : ℕ} (hu : 1<u) (hm : 1<m) (_hc : c=1 ∨ c=3)
    (eq : u^2+u+1=c*b*m^3) :
    ∃ r s x y : ℤ, 0<r ∧ r^2+r*s+s^2=c*b ∧ 0≤x ∧ x≤y ∧ x^2-x*y+y^2=m ∧
      |r*(x^3+y^3-3*x*y^2)+3*s*x*y*(x-y)|=1 := by
  exact reduce_form (u:=(u:ℤ)) (by omega) (by omega) (by exact_mod_cast eq)

end Thue366
#print axioms Thue366.reduce_form
#print axioms Thue366.extract
