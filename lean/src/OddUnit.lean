import OddUnitFactor
import OddUnitRoot

namespace Odd366

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- In the shared case take k=(u-1)/3. In the separate case take k=u.
The two target elements have evaluation at u equal to their norm. -/
theorem choose_target {u M : ℤ} (hu : 1<u)
    (he : u^2+u+1=M ∨ u^2+u+1=3*M) :
    ∃ k t : ℤ, 0<k ∧ (t=1 ∨ t=2) ∧
      (1+k*t)^2-(1+k*t)*k+k^2=M ∧ 1+k*t+u*k=M := by
  rcases he with he|he
  · exact ⟨u,1,by omega,.inl rfl,by linarith only [he],by linarith only [he]⟩
  obtain ⟨k,h|h|h⟩ : ∃ k : ℤ, u=3*k+1 ∨ u=3*k ∨ u=3*k+2 := ⟨u/3,by omega⟩
  · rw [h] at he
    exact ⟨k,2,by omega,.inr rfl,by linarith only [he],by rw [h]; linarith only [he]⟩
  · rw [h] at he
    ring_nf at he
    omega
  · rw [h] at he
    ring_nf at he
    omega

/-- Absorb the unit relating the target to a p-th power. -/
theorem power_exists {u m : ℤ} {p : ℕ} (hu : 1<u) (hm : 1<m) (hodd : ¬(2:ℤ)∣m)
    (hp : Nat.Prime p) (h5 : 5≤p)
    (he : u^2+u+1=m^p ∨ u^2+u+1=3*m^p) :
    ∃ k t : ℤ, 0<k ∧ (t=1 ∨ t=2) ∧ ∃ z : E, z^p = (⟨1+k*t,k⟩ : E) := by
  obtain ⟨k,t,hk,ht,hw,hwu⟩ := choose_target hu he
  have hQ : m^p ∣ u^2+u+1 := by
    rcases he with h|h
    · rw [h]
    · rw [h]
      exact dvd_mul_left _ _
  have hd := (dvd_pow_self m hp.ne_zero).trans hQ
  obtain ⟨z,_,hv,hvu⟩ := lift_power hu hm hodd hd hQ
  let w : E := ⟨1+k*t,k⟩
  have hv' : (z^p).norm=m^p := (norm_E (z^p)).trans hv
  have hw' : w.norm=m^p := (norm_E w).trans hw
  have hw'' : m^p ∣ w.re+u*w.im := dvd_of_eq hwu.symm
  obtain ⟨e,hn,he'⟩ := associated (pow_pos (by omega : 0<m) p) hQ (z^p) w hv' hw' hvu hw''
  exact ⟨k,t,hk,ht,e^p*z,(absorb_unit hp h5 e z hn).trans he'⟩

end Odd366

#print axioms Odd366.choose_target
#print axioms Odd366.power_exists
