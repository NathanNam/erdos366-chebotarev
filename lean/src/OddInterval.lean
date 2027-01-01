import FullWindow

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

def form (a b : ℤ) := a^3+b^3-3*a*b^2
def normE (a b : ℤ) := a^2-a*b+b^2

private lemma large_factor {X P T : ℤ} (hx : 0≤X) (hp : 0≤P)
    (hu : X≤T) (hv : 2*P≤T) :
    T^2 ≤ 3*T^2-X^2-X*P-P^2 := by
  have ht : 0 ≤ T := by omega
  have tx := mul_le_mul hu hu hx ht
  have t1 := mul_le_mul hu hv (by omega) ht
  have t2 := mul_le_mul hv hv (by omega) ht
  linarith only [tx,t1,t2,sq_nonneg T]

theorem forbid {x y : ℤ} (hx : 0≤x) (hy : 0<y) (hxy : x≤y) (hf : |form x y|=1)
    (L H p q : ℤ) (hl : L ≤ y) (hh : y ≤ H)
    (row : 0≤L ∧ 0≤p ∧ 2*p≤q ∧ H<q ∧ Int.gcd q p=1 ∧
      2*q < L^2 ∧ 2* |form p q| *H < q^2) : False := by
  obtain ⟨hl0,hp,hpq,hq,hg,h1,h2⟩ := row
  have hq0 : 0 < q := by omega
  have hne : p*y-x*q≠0 := by
    intro he
    have hd : q ∣ p*y := by rw [sub_eq_zero.mp he]; exact dvd_mul_left _ _
    have := Int.le_of_dvd hy ((Int.isCoprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left hd)
    omega
  let R := 3*(y*q)^2-(x*q)^2-x*q*(p*y)-(p*y)^2
  have hr : (y*q)^2 ≤ R := large_factor (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hxy hq0.le) (by nlinarith only [mul_le_mul_of_nonneg_right hpq hy.le])
  have hfit : (y*q)^2 ≤ |form x y*q^3 - form p q*y^3| := by
    rw [show form x y*q^3 - form p q*y^3 = (p*y-x*q)*R by unfold form R; ring,abs_mul,
      abs_of_nonneg ((sq_nonneg (y*q)).trans hr)]
    exact hr.trans (le_mul_of_one_le_left ((sq_nonneg (y*q)).trans hr)
      (by have := abs_pos.mpr hne; omega : 1 ≤ |p*y-x*q|))
  have hu := hfit.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,hf,one_mul,abs_of_pos (by positivity : 0<q^3),
    abs_of_pos (by positivity : 0<y^3)] at hu
  have l : 2*q < y^2 := h1.trans_le (pow_le_pow_left₀ hl0 hl 2)
  have h : 2* |form p q| *y < q^2 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hh (by positivity)) h2
  linarith only [hu,mul_lt_mul_of_pos_right l (by positivity : 0<q^2),
    mul_lt_mul_of_pos_right h (by positivity : 0<y^2)]

end Odd366
#print axioms Odd366.forbid
