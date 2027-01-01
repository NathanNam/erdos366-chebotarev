import OddLinear

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- In the product (j+3)(j+2), only one factor is even. Its half
    is positive and below 2^(j+1). -/
theorem choose_two_bit (j : ℕ) :
    ∃ k m : ℕ, Odd m ∧ (j+3).choose 2 = 2^k*m ∧ k ≤ j := by
  have ht : j+3 < 2^(j+2) := by
    induction j with
    | zero => decide
    | succ j ih => rw [show j.succ+2=j+2+1 by omega,pow_succ]; omega
  obtain ⟨x,r,hx,hr,he⟩ :
      ∃ x r : ℕ, 0<x ∧ Odd r ∧ 2*x≤j+3 ∧ (j+3)*(j+2)=2*x*r := by
    by_cases h : (j+3)%2=0
    · exact ⟨(j+3)/2,j+2,by omega,Nat.odd_iff.mpr (by omega),by omega,
        by rw [show 2*((j+3)/2)=j+3 by omega]⟩
    · exact ⟨(j+2)/2,j+3,by omega,Nat.odd_iff.mpr (by omega),by omega,
        by rw [show 2*((j+2)/2)=j+2 by omega,mul_comm]⟩
  obtain ⟨k,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  refine ⟨k,m*r,hm.mul hr,?_,?_⟩
  · rw [Nat.choose_two_right,show j+3-1=j+2 by omega,he.2,mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),hkm,mul_assoc]
  · have hx' : 2^k≤x := Nat.le_of_dvd hx ⟨m,hkm⟩
    by_contra! high
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1≤k by omega)
    rw [show j+2=j+1+1 by omega,pow_succ] at ht
    omega

theorem choose_extra {b : ℤ} (hb : Even b) (j : ℕ) :
    ∃ m : ℤ, Odd m ∧ ∃ r : ℤ, m*b^(j+1)=2*((j+3).choose 2:ℤ)*r := by
  obtain ⟨k,m,hm,he,hk⟩ := choose_two_bit j
  obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 hk
  obtain ⟨w,hw⟩ := hb.two_dvd
  have hv' : (2:ℤ)^j=(2:ℤ)^k*v := by exact_mod_cast hv
  refine ⟨m,(Int.odd_coe_nat _).mpr hm,v*w^(j+1),?_⟩
  rw [he,hw,mul_pow,pow_succ (2:ℤ),hv']
  push_cast
  ring

theorem deeper_term {p : ℕ} {b : ℤ} (hb : Even b) (L : ℕ → ℤ) (j : ℕ) :
    Deeper ((p.choose 2:ℤ)*b^2) ((p.choose (j+3):ℤ)*b^(j+3)*L (j+3)) := by
  obtain ⟨m,hm,r,he⟩ := choose_extra hb j
  have hc : (p.choose (j+3):ℤ)*(j+3).choose 2 =
      (p.choose 2:ℤ)*(p-2).choose (j+1) := by
    exact_mod_cast (by simpa using Nat.choose_mul (n:=p) (show 2 ≤ j+3 by omega))
  refine ⟨m,hm,r*((p-2).choose (j+1):ℤ)*L (j+3),?_⟩
  rw [show j+3=j+1+2 by omega,pow_add]
  linear_combination (p.choose (j+3):ℤ)*b^2*L (j+3)*he + 2*r*b^2*L (j+3)*hc

theorem even_quadratic {p : ℕ} {b : ℤ} {L : ℕ → ℤ}
    (hp : Nat.Prime p) (h5 : 5≤p) (hb : Even b)
    (hsum : (∑ i ∈ Finset.range (p+1), (p.choose i : ℤ)*b^i*L i)=L 0)
    (h1 : L 1=0) (hl : Odd (L 2)) : b=0 := by
  have h := deeper_sum _ (p-2) (deeper_term (p:=p) hb L)
  have hz : (p.choose 2:ℤ)*b^2 = 0 := by
    apply deeper_cancel h hl
    rw [Finset.sum_range_succ',show p = p-2+1+1 by omega,
      Finset.sum_range_succ',Finset.sum_range_succ'] at hsum
    simp only [show p-2+1+1=p by omega, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, one_mul, zero_add, h1,mul_zero,add_zero] at hsum
    exact add_right_cancel (hsum.trans (zero_add (L 0)).symm)
  have hc : 0 < (p.choose 2:ℤ) := by exact_mod_cast Nat.choose_pos hp.two_le
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hc.ne')

end Odd366

#print axioms Odd366.choose_two_bit
#print axioms Odd366.choose_extra
#print axioms Odd366.deeper_term
#print axioms Odd366.even_quadratic
