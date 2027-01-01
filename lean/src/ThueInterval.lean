import FullWindow

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

def form (r s x y : ℤ) := r*(x^3+y^3-3*x*y^2)+3*s*x*y*(x-y)

/-- On the sector the divided difference is a concave quadratic.
Its endpoint bounds follow from the approximation at p/q. -/
private theorem large_factor {r s x y p q : ℤ}
    (hr : 0<r) (hx : 0≤x) (hy : 0<y) (hxy : x≤y)
    (hp : 0<p) (hpq : p<q) (hf : |form r s p q| ≤ r*q^2) :
    r*(y*q)^2 ≤ r*(3*(y*q)^2-(x*q)^2-x*q*(p*y)-(p*y)^2)+
      3*s*(y*q)*(y*q-x*q-p*y) := by
  have hq : 0<q := by omega
  have hqp : 0<q-p := by omega
  have h0 : r*q^2 ≤ r*(3*q^2-p^2)+3*s*q*(q-p) := by
    apply le_of_mul_le_mul_left _ hp
    have h := mul_le_mul_of_nonneg_right (show p+1 ≤ q by omega) (show 0 ≤ r*q^2 by positivity)
    have ht := (le_abs_self (form r s p q)).trans hf
    unfold form at ht
    linarith only [ht,h]
  have h1 : r*q^2 ≤ r*(2*q^2-q*p-p^2)-3*s*q*p := by
    apply le_of_mul_le_mul_left _ hqp
    have h := mul_le_mul_of_nonneg_right (show q-p+1 ≤ q by omega) (show 0 ≤ r*q^2 by positivity)
    have ht := (neg_le_abs (form r s p q)).trans hf
    unfold form at ht
    linarith only [ht,h]
  have hgap : 0≤y-x := sub_nonneg.mpr hxy
  have a := mul_le_mul_of_nonneg_left h0 (show 0 ≤ y*(y-x) by positivity)
  have b := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x*y by positivity)
  have rem : 0 ≤ r*q^2*x*(y-x) := by positivity
  linarith only [a,b,rem]

theorem strong {r s x y L H p q : ℤ} (hr : 0<r) (hx : 0≤x)
    (hy : 0<y) (hxy : x≤y) (hf : |form r s x y|=1)
    (hl : L≤y) (hh : y≤H)
    (row : 0≤L ∧ 0<p ∧ p<q ∧ (H<q ∨ |form r s p q|≠1) ∧ Int.gcd q p=1 ∧
      2*q<r*L^2 ∧ 2* |form r s p q| * H < r*q^2) : False := by
  obtain ⟨hl0,hp,hpq,hq,hg,h1,h2⟩ := row
  have hq0 : 0 < q := by omega
  have hne : p*y-x*q≠0 := by
    intro he
    have hd : q ∣ p*y := by rw [sub_eq_zero.mp he]; exact dvd_mul_left _ _
    have hdiv := (Int.isCoprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left hd
    rcases hq with hq|hbad
    · have := Int.le_of_dvd hy hdiv
      omega
    obtain ⟨k,hk⟩ := hdiv
    have ht : x=p*k := mul_right_cancel₀ hq0.ne'
      ((sub_eq_zero.mp he).symm.trans (by rw [hk];ring))
    have hmul : form r s x y = k^3*form r s p q := by
      rw [ht,hk]
      unfold form
      ring
    rw [hmul,abs_mul] at hf
    have hnz : |form r s p q|≠0 := by
      intro h
      rw [h,mul_zero] at hf
      contradiction
    have hone : |form r s p q| ≤ 1 := Int.le_of_dvd (by decide) ⟨|k^3|,hf.symm.trans (mul_comm _ _)⟩
    have := abs_nonneg (form r s p q)
    omega
  let R := r*(3*(y*q)^2-(x*q)^2-x*q*(p*y)-(p*y)^2)+3*s*(y*q)*(y*q-x*q-p*y)
  have ht : |form r s p q| ≤ r*q^2 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*H by omega) (abs_nonneg (form r s p q))
    linarith only [h,h2]
  have hR : r*(y*q)^2 ≤ R := large_factor hr hx hy hxy hp hpq ht
  have hpos : 0 ≤ r*(y*q)^2 := by positivity
  have hfit : r*(y*q)^2 ≤ |form r s x y*q^3 - form r s p q*y^3| := by
    rw [show form r s x y*q^3 - form r s p q*y^3 = (p*y-x*q)*R by unfold form R; ring,
      abs_mul,abs_of_nonneg (hpos.trans hR)]
    exact hR.trans (le_mul_of_one_le_left (hpos.trans hR)
      (by have := abs_pos.mpr hne; omega : 1 ≤ |p*y-x*q|))
  have hu := hfit.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,hf,one_mul,abs_of_pos (by positivity : 0<q^3),
    abs_of_pos (by positivity : 0<y^3)] at hu
  have l : 2*q < r*y^2 := h1.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 2) hr.le)
  have h : 2* |form r s p q| *y < r*q^2 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hh (by positivity)) h2
  linarith only [hu,mul_lt_mul_of_pos_right l (by positivity : 0<q^2),
    mul_lt_mul_of_pos_right h (by positivity : 0<y^2)]

end Thue366
#print axioms Thue366.strong
