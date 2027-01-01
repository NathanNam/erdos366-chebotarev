import ThueExtra
import ThueLimits

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

variable {n u c d t : ℕ}

theorem strengthened (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hc : c=1 ∨ c=3) (hd : 4099 ≤ d) (h6 : d%6=1)
    (eq : u^2+u+1=c*d^3*t^2) : 16387 ≤ d := by
  by_contra! hh
  have hu := size_u hn hf he
  have ht := square_six (Odd366.root_gt hn he) eq
  have e : (2*u+1)^2+3=c*d^3*(2*t)^2 := by
    rw [mul_pow,←mul_assoc,mul_right_comm (c*d^3),←eq]
    ring
  have h := Kernel366.coverExtra hd hh h6 hc (x:=2*u+1) (y:=2*t)
    (by omega) (by omega) (by omega) (by omega) e
  rw [show (2*u+1)/2=u by omega] at h
  exact Kernel366.reject hn hf he h

def Limits (c d t : ℕ) : Prop :=
  Bounds c d t ∧ 16387 ≤ d ∧ d%6=1

theorem full_factors (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    ∃ c d t : ℕ, (c=1 ∨ c=3) ∧ Squarefree d ∧
      (∀ p ∈ d.primeFactors, p%3=1 ∧ Odd (n.factorization p)) ∧
      u^2+u+1=c*d^3*t^2 ∧ Limits c d t ∧ (2^150 ≤ u → 65539 ≤ d) := by
  obtain ⟨c,d,t,hc,hs,hp,eq,h,high⟩ := factors hn hf he
  have h6 := Kernel366.six hs (fun p hp' => (hp p hp').1)
  exact ⟨c,d,t,hc,hs,hp,eq,⟨h,strengthened hn hf he hc h.2.2.1 h6 eq,h6⟩,high⟩

theorem full_mixed (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hc : c=1 ∨ c=3) (hp : Nat.Prime d) (eq : u^2+u+1=c*d^3*t^2) :
    Limits c d t := by
  have h := mixed hn hf he hc hp eq
  have hd : d ∣ u^2+u+1 := by
    rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self d (by decide : 3≠0)) c) _
  have hl := h.2.2.1
  have mod3 := (Factor366.primitive (Odd366.root_gt hn he) hp (by omega) hd).2
  have h6 : d%6=1 := by have := hp.eq_two_or_odd;omega
  exact ⟨h,strengthened hn hf he hc hl h6 eq,h6⟩

theorem cube_floor (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    2^34 < u ∧ 2^102 < n+1 := by
  obtain ⟨c,d,t,hc,_,_,eq,h,_⟩ := full_factors hn hf he
  have lo := Nat.mul_le_mul (Nat.mul_le_mul (show 1≤c by omega)
    (Nat.pow_le_pow_left h.2.1 3)) (Nat.pow_le_pow_left h.1.1 2)
  have hl : 2^34 < u := by
    by_contra! hz
    have hh := Nat.pow_le_pow_left hz 2
    omega
  exact ⟨hl,he.symm ▸ (show 2^102 < u^3 from
    (by decide : (2:ℕ)^102 < (2^34+1)^3).trans_le (Nat.pow_le_pow_left hl 3))⟩

end Thue366
#print axioms Thue366.strengthened
#print axioms Thue366.full_factors
#print axioms Thue366.full_mixed
#print axioms Thue366.cube_floor
