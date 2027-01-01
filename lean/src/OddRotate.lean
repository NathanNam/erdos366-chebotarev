import OddRows

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

theorem wedge {a b : ℤ} (hb : 0≤b) :
    ∃ x y : ℤ, 0≤x ∧ x≤y ∧ |form x y|=|form a b| ∧ normE x y=normE a b := by
  rcases le_total a 0 with h|h
  · refine ⟨b,b-a,hb,by omega,?_,?_⟩
    · rw [show form b (b-a) = -form a b by unfold form; ring,abs_neg]
    · unfold normE; ring
  rcases le_total a b with t|t
  · exact ⟨a,b,h,t,rfl,rfl⟩
  refine ⟨a-b,a,by omega,by omega,?_,?_⟩
  · rw [show form (a-b) a = -form a b by unfold form; ring,abs_neg]
  · unfold normE;ring

theorem thue {a b : ℤ} (hf : |form a b|=1) (hn : normE a b≤2^102) :
    normE a b=1 ∨ normE a b=7 := by
  have : ∃ x y : ℤ, 0≤x ∧ x≤y ∧ |form x y|=|form a b| ∧ normE x y=normE a b := by
    rcases le_total 0 b with h|h
    · exact wedge h
    obtain ⟨x,y,hx,hxy,he,hg⟩ := wedge (a:=-a) (neg_nonneg.mpr h)
    rw [show form (-a) (-b) = -form a b by unfold form;ring,abs_neg] at he
    rw [show normE (-a) (-b)=normE a b by unfold normE;ring] at hg
    exact ⟨x,y,hx,hxy,he,hg⟩
  obtain ⟨x,y,hx,hxy,he,hg⟩ := this
  rw [←hg]
  exact sector hx (hx.trans hxy) hxy (he.trans hf) (hg.trans_le hn)

end Odd366
#print axioms Odd366.wedge
#print axioms Odd366.thue
