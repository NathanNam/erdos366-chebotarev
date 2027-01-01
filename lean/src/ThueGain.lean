import ThueInterval

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

def gain (r s : ℤ) := if 2*r≤s then r+s else r

/-- For s ≥ 2r the portion x/y ≥ 1/3 of the sector cannot contribute. -/
theorem narrow {r s x y : ℤ} (hr : 0<r) (hx : 0≤x) (hy : 2≤y)
    (hxy : x≤y) (hf : |form r s x y|=1) (hs : 2*r≤s) : 3*x<y := by
  by_contra! h
  have hy0 : 0<y := by omega
  have upper : form r s x y ≤ -(r*y^3) := by
    have a := mul_le_mul_of_nonneg_left hxy (show 0 ≤ r*x^2 by positivity)
    have b := mul_nonneg (show 0 ≤ s-2*r by omega)
      (show 0 ≤ x*y*(y-x) by have : 0 ≤ y-x := (by omega); positivity)
    have c := mul_nonneg (show 0 ≤ 7*x-2*y by omega)
      (show 0 ≤ r*y*(y-x) by have : 0 ≤ y-x := (by omega); positivity)
    unfold form
    linarith only [a,b,c]
  have d := (pow_le_pow_left₀ (by decide : (0:ℤ)≤2) hy 3).trans
    (le_mul_of_one_le_left (show 0≤y^3 by positivity) (by omega : 1≤r))
  have hf' := neg_le_abs (form r s x y)
  linarith only [upper,d,hf',hf]

private theorem narrow_factor {r s X P T : ℤ} (hr : 0<r) (hs : 2*r≤s)
    (hx : 0≤X) (hp : 0≤P) (hu : 3*X≤T) (hv : 3*P≤T) :
    (r+s)*T^2 ≤ r*(3*T^2-X^2-X*P-P^2) + 3*s*T*(T-X-P) := by
  have ht : 0 ≤ T := by omega
  have a : T^2 ≤ 3*T^2-X^2-X*P-P^2 := by
    have a1 := mul_le_mul hu hu (by omega) ht
    have a2 := mul_le_mul hu hv (by omega) ht
    have a3 := mul_le_mul hv hv (by omega) ht
    linarith only [a1,a2,a3,sq_nonneg T]
  have b := mul_le_mul_of_nonneg_left (show T ≤ 3*(T-X-P) by omega)
    (show 0 ≤ s*T by have : 0<s := (by omega); positivity)
  linarith only [mul_le_mul_of_nonneg_left a hr.le,b]

theorem forbid {r s x y L H p q : ℤ} (hr : 0<r) (hx : 0≤x)
    (hy : 2≤y) (hxy : x≤y) (hf : |form r s x y|=1)
    (hl : L≤y) (hh : y≤H)
    (row : 0≤L ∧ 0<p ∧ p<q ∧ (H<q ∨ |form r s p q|≠1) ∧ Int.gcd q p=1 ∧
      2*q<gain r s*L^2 ∧ 2* |form r s p q| * H < gain r s*q^2 ∧ (2*r≤s → 3*p≤q)) : False := by
  have hy0 : 0<y := by omega
  by_cases hs : 2*r≤s
  case neg =>
    simp only [gain,ite_eq_right hs] at row
    obtain ⟨a,b,c,d,e,f,g,_⟩ := row
    exact strong hr hx hy0 hxy hf hl hh ⟨a,b,c,d,e,f,g⟩
  simp only [gain,ite_eq_left hs] at row
  obtain ⟨hl0,hp,hpq,hq,hg,h1,h2,h3⟩ := row
  have h3p := h3 hs
  have h3x := narrow hr hx hy hxy hf hs
  have hrs : 0<r+s := by omega
  have hq0 : 0 < q := by omega
  have hne : p*y-x*q≠0 := by
    intro he
    have hd : q ∣ p*y := by rw [sub_eq_zero.mp he]; exact dvd_mul_left _ _
    have hdiv := (Int.isCoprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left hd
    rcases hq with hq|hbad
    · have := Int.le_of_dvd hy0 hdiv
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
  have hR : (r+s)*(y*q)^2 ≤ R := by
    apply narrow_factor hr hs (by positivity) (by positivity)
    · linarith only [mul_le_mul_of_nonneg_right h3x.le hq0.le]
    · linarith only [mul_le_mul_of_nonneg_right h3p hy0.le]
  have hpos : 0 ≤ (r+s)*(y*q)^2 := by positivity
  have hfit : (r+s)*(y*q)^2 ≤ |form r s x y*q^3 - form r s p q*y^3| := by
    rw [show form r s x y*q^3 - form r s p q*y^3 = (p*y-x*q)*R by unfold form R; ring,
      abs_mul,abs_of_nonneg (hpos.trans hR)]
    exact hR.trans (le_mul_of_one_le_left (hpos.trans hR)
      (by have := abs_pos.mpr hne; omega : 1 ≤ |p*y-x*q|))
  have hu := hfit.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,hf,one_mul,abs_of_pos (by positivity : 0<q^3),
    abs_of_pos (by positivity : 0<y^3)] at hu
  have l : 2*q < (r+s)*y^2 := h1.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 2) hrs.le)
  have h : 2* |form r s p q| *y < (r+s)*q^2 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hh (by positivity)) h2
  linarith only [hu,mul_lt_mul_of_pos_right l (by positivity : 0<q^2),
    mul_lt_mul_of_pos_right h (by positivity : 0<y^2)]

end Thue366
#print axioms Thue366.narrow
#print axioms Thue366.forbid
