import KernelShape

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem linear {D x y p q H : ℤ} (hy : 0<y) (hx : 0<x)
    (hp : 0<p) (hq : 0<q) (hD : 0<D) (hi : x ≤ H)
    (eq : x^2+3=D*y^2) (lo : 3*q<x)
    (small : (p^2-D*q^2)^2*(H^2+3)<D*p^2) : p*y=x*q := by
  have ha : |p^2-D*q^2| *y<p := by
    have h : D*((|p^2-D*q^2| *y)^2) < D*p^2 := by
      rw [mul_pow,sq_abs,mul_left_comm,←eq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (add_le_add_left (pow_le_pow_left₀ hx.le hi 2) 3) (sq_nonneg _)) small
    by_contra! h'
    exact h.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h' 2) hD.le)
  by_contra ne
  have h1 : 1 ≤ |p*y-x*q| := by
    have := abs_pos.mpr (sub_ne_zero.mpr ne)
    omega
  have h2 : p*y+x*q ≤ |(p^2-D*q^2)*y^2+3*q^2| := by
    rw [show (p^2-D*q^2)*y^2+3*q^2=(p*y-x*q)*(p*y+x*q) by
      linear_combination q^2*eq, abs_mul,abs_of_pos (by positivity : 0<p*y+x*q)]
    exact le_mul_of_one_le_left (by positivity) h1
  have h3 := h2.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (sq_nonneg y),abs_of_pos (by positivity : 0<3*q^2)] at h3
  linarith only [h3,mul_lt_mul_of_pos_right ha hy,mul_lt_mul_of_pos_right lo hq]

theorem primitive {D x y p q : ℕ} (hy : 0<y) (hq : 0<q) (eq : x^2+3=D*y^2)
    (hc : Nat.Coprime p q) (e : p*y=x*q) : x=p ∧ y=q := by
  have h : q ∣ p*y := by rw [e]; exact dvd_mul_left _ _
  obtain ⟨k,rfl⟩ := hc.symm.dvd_of_dvd_mul_left h
  have ex : x=p*k := mul_right_cancel₀ hq.ne' (e.symm.trans (by ring))
  rw [ex,mul_pow,mul_pow] at eq
  have hd : k^2 ∣ 3 := (Nat.dvd_add_right (dvd_mul_left _ _)).mp
    (eq.symm ▸ (show k^2 ∣ D*(q^2*k^2) from dvd_mul_of_dvd_right (dvd_mul_left _ _) D))
  have hs := Nat.le_of_dvd (by decide : 0<3) hd
  have hk : k=1 := by
    have h0 : k ≠ 0 := by rintro rfl; simp at hy
    nlinarith
  simp [ex,hk]

end Kernel366
#print axioms Kernel366.linear
#print axioms Kernel366.primitive
