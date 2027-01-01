import OddInterval
import OddGen

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

private lemma quotient {u A B : ℤ} (hu : 1<u)
    (h : A^2-A*B+B^2=u^2+u+1) (hd : u^2+u+1 ∣ A+u*B)
    (hb : (3:ℤ) ∣ B) : |A|=1 ∨ |A-B|=1 := by
  obtain ⟨k,hk⟩ := hd
  have eq : (B-k*u)^2-k*(B-k*u)+k^2=1 := by
    apply mul_left_cancel₀ (by nlinarith : u^2+u+1≠0)
    rw [show A=k*(u^2+u+1)-u*B by linarith] at h
    linarith only [h]
  have hl : -1 ≤ k ∧ k ≤ 1 := by
    have ht : 3*k^2 ≤ 4 := by nlinarith only [eq,sq_nonneg (2*(B-k*u)-k)]
    constructor <;> nlinarith
  have hl' : -1 ≤ B-k*u ∧ B-k*u ≤ 1 := by
    have ht : 3*(B-k*u)^2 ≤ 4 := by nlinarith only [eq,sq_nonneg (2*k-(B-k*u))]
    constructor <;> nlinarith
  generalize ht : B-k*u=t at eq hl'
  have hd : A=k*(u^2+u+1)-u*B := by linarith
  rw [show B=t+k*u by linarith] at hd hb
  have hB : B=t+k*u := by linarith
  rw [hd,hB]
  obtain ⟨kl,ku⟩ := hl
  obtain ⟨tl,tu⟩ := hl'
  interval_cases k <;> interval_cases t <;> norm_num at eq <;> norm_num at hb <;>
    ring_nf <;> norm_num

theorem extract {u m : ℤ} (hu : 1<u) (hm : 1<m) (he : u^2+u+1=m^3) :
    ∃ x y : ℤ, |form x y|=1 ∧ normE x y=m := by
  have hodd : ¬ (2:ℤ) ∣ m := by
    rintro ⟨r,rfl⟩
    obtain ⟨i,rfl|rfl⟩ : ∃ i : ℤ, u=2*i ∨ u=2*i+1 := ⟨u/2,by omega⟩
    all_goals ring_nf at he
    all_goals omega
  obtain ⟨a,b,hN,hD⟩ := norm_gen hu hm hodd (by rw [he]; exact dvd_pow_self _ (by decide : 3≠0))
  let A := form a b
  let B := 3*a*b*(a-b)
  have h : A^2-A*B+B^2=u^2+u+1 := by
    rw [he,←hN]
    unfold A B form
    ring
  have hd : u^2+u+1 ∣ A+u*B := by
    obtain ⟨v,hv⟩ := hD
    have d : u^2+u+1 ∣ (a+u*b)^3 := by rw [hv,mul_pow,←he];exact dvd_mul_right _ _
    rw [show A+u*B=(a+u*b)^3-(u^2+u+1)*(3*a*b^2+(u-1)*b^3) by unfold A B form;ring]
    exact dvd_sub d (dvd_mul_right _ _)
  rcases quotient hu h hd (by unfold B; exact ⟨a*b*(a-b),by ring⟩) with ha|ha
  · exact ⟨a,b,ha,hN⟩
  refine ⟨a-b,-b,?_,?_⟩
  · rwa [show form (a-b) (-b)=A-B by unfold A B form; ring]
  · rw [← hN];unfold normE;ring

end Odd366
#print axioms Odd366.extract
