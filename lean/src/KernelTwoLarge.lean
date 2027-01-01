import KernelTinyOrders
namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

/-- If m=u−1 is bracketed strictly between consecutive squares and
all its prime divisors exceed the cube root, u³−1 cannot be powerful. -/
theorem bracket_reject {n m : ℕ} (hf : Nat.Full 2 n) (he : n+1=(m+1)^3)
    (hm : 1<m) (b t : ℕ) (hb : 3<b) (h : m<b^3)
    (hlo : t^2<m) (hhi : m<(t+1)^2)
    (hmin : ∀ {p : ℕ}, Nat.Prime p → p ∣ m → b≤p) : False := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm.ne'
  have low := hmin hp hd
  have e : n=m*(m*(m+3)+3) := by
    apply Nat.add_right_cancel (m:=1)
    rw [he]
    ring
  have hn : n≠0 := by rw [e];positivity
  have hpn : p ∣ n := by rw [e];exact dvd_mul_of_dvd_left hd _
  have dv := hf p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩)
  rw [e] at dv
  have hc : ¬p ∣ m*(m+3)+3 := by
    intro bad
    have h3 : p ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (m+3))).mp bad
    have := Nat.le_of_dvd (by decide) h3
    omega
  obtain ⟨d,heq⟩ := ((hp.coprime_iff_not_dvd.mpr hc).pow_left 2).dvd_of_dvd_mul_right dv
  have hd1 : d≠1 := by
    intro h1
    rw [h1,mul_one] at heq
    rcases le_or_gt p t with a|a
    · exact hlo.not_ge (heq.trans_le (Nat.pow_le_pow_left a 2))
    · exact hhi.not_ge ((Nat.pow_le_pow_left (show t+1≤p by omega) 2).trans_eq heq.symm)
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd hd1
  have hq' : q ∣ m := by rw [heq]; exact dvd_mul_of_dvd_right hdq _
  have loq := hmin hq hq'
  have hd0 : 0<d := by by_contra! hz;rw [show d=0 by omega,mul_zero] at heq;omega
  apply h.not_ge
  rw [heq,show b^3=b^2*b by ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left low 2) (loq.trans (Nat.le_of_dvd hd0 hdq))

theorem two_large {n u : ℕ} (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hu : u=690845140450082 ∨ u=9494342272670) : False := by
  rcases hu with rfl|rfl
  · exact bracket_reject (m:=690845140450081) hf he (by decide) 313973 26283933
      (by decide) (by decide) (by decide) (by decide) first_lower
  · exact bracket_reject (m:=9494342272669) hf he (by decide) 24541 3081289
      (by decide) (by decide) (by decide) (by decide) second_lower

end Kernel366
#print axioms Kernel366.bracket_reject
#print axioms Kernel366.two_large
