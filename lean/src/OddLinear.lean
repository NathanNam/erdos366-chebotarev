import FullWindow

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- An odd multiple of x is a multiple of twice z. -/
def Deeper (z x : ℤ) : Prop := ∃ m : ℤ, Odd m ∧ ∃ r : ℤ, m*x = 2*z*r

theorem deeper_sum {z : ℤ} (f : ℕ → ℤ) (r : ℕ) (h : ∀ i, Deeper z (f i)) :
    Deeper z (∑ i ∈ Finset.range r, f i) := by
  induction r with
  | zero => exact ⟨1,odd_one,0,by simp⟩
  | succ r ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨a,ha,b,hb⟩ := ih
    obtain ⟨c,hc,d,hd⟩ := h r
    refine ⟨a*c,ha.mul hc,c*b+a*d,?_⟩
    linear_combination c*hb + a*hd

theorem deeper_cancel {z x w : ℤ} (h : Deeper z x) (ho : Odd w)
    (he : x + z*w = 0) : z = 0 := by
  obtain ⟨m,hm,r,hr⟩ := h
  by_contra hn
  have ee : m*w = 2*(-r) := by
    apply mul_left_cancel₀ hn
    linear_combination m*he - hr
  exact Int.not_even_iff_odd.mpr (hm.mul ho) (even_iff_two_dvd.mpr ⟨-r,ee⟩)

theorem even_linear {p : ℕ} {b : ℤ} {L : ℕ → ℤ}
    (hp : Nat.Prime p) (h5 : 5≤p) (hb : Even b)
    (hsum : (∑ i ∈ Finset.range (p+1), (p.choose i : ℤ)*b^i*L i)=L 0)
    (hl : Odd (L 1)) : b=0 := by
  have ht (i : ℕ) : Deeper b ((p.choose (i+1+1) : ℤ)*b^(i+1+1)*L (i+1+1)) := by
    obtain ⟨c,hc⟩ := hb.two_dvd
    refine ⟨1,odd_one,(p.choose (i+1+1) : ℤ)*b^i*c*L (i+1+1),?_⟩
    rw [pow_succ,pow_succ,hc]
    ring
  have h := deeper_sum _ (p-1) ht
  have ho : Odd (p : ℤ) := (Int.odd_coe_nat p).mpr (hp.odd_of_ne_two (by omega))
  apply deeper_cancel h (ho.mul hl)
  rw [Finset.sum_range_succ',show p = p-1+1 by omega] at hsum
  rw [Finset.sum_range_succ'] at hsum
  simp only [show p-1+1=p by omega, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, pow_zero, one_mul, zero_add, pow_one] at hsum
  linarith only [hsum]

end Odd366
#print axioms Odd366.deeper_sum
#print axioms Odd366.deeper_cancel
#print axioms Odd366.even_linear
