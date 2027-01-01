import SplitTop

namespace Factor366
open Weighted93
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 12000

/-- Multiplication by the inverse of one Pell unit gives a gap.
There is no need to classify the other positive solutions. -/
theorem pell_gap {p q x y : ℤ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x)
    (h0 : p^2 - 3*q^2 = 1) (h : 3*x^2 - y^2 = 3) (hy : 3*q < y) :
    3*(p + 2*q) ≤ y := by
  have yp : 0 < y := by omega
  let C := p*x - q*y
  let D := p*y - 3*q*x
  have eq : 3*C^2-D^2 = 3 := by
    unfold C D
    linear_combination (3*x^2-y^2)*h0 + h
  have pc : 0 < C := by
    have aux : 3*(p*x)^2 - 3*(q*y)^2 = y^2+3*p^2 := by
      linear_combination p^2*h + y^2*h0
    apply sub_pos.mpr
    by_contra! hn
    have t := pow_le_pow_left₀ (mul_pos hp hx).le hn 2
    nlinarith only [aux,t,sq_nonneg y,mul_pos hp hp]
  have pd : 0 < D := by
    have aux : (p*y)^2 - (3*q*x)^2 = y^2-(3*q)^2 := by
      linear_combination -3*q^2*h + y^2*h0
    apply sub_pos.mpr
    by_contra! hn
    have t := pow_le_pow_left₀ (mul_pos hp yp).le hn 2
    nlinarith only [aux,t,mul_pos (sub_pos.mpr hy) (show 0 < y+3*q by omega)]
  have c2 : 2 ≤ C := by
    by_contra! ht
    have one : C=1 := by omega
    nlinarith only [one,eq,mul_pos pd pd]
  have d3 : 3 ≤ D := by
    by_contra! ht
    have le : D ≤ 2 := by omega
    nlinarith only [eq,pow_le_pow_left₀ pd.le le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) c2 2]
  have back : 3*q*C+p*D=y := by
    unfold C D
    linear_combination y*h0
  linarith only [back,mul_le_mul_of_nonneg_left c2 hq.le,mul_le_mul_of_nonneg_left d3 hp.le]

/-- The Pell unit used here is (2+√3)^80. Only its norm and size are needed. -/
theorem no_three_square {u : ℕ} (lo : 2^151 < u) (hi : u < 2^152) (k : ℕ) :
    u^2+u+1 ≠ 3*k^2 := by
  intro bad
  have hk : 0 < k := by
    by_contra! h
    rw [show k=0 by omega] at bad
    norm_num at bad
  have h : (u:ℤ)^2 + u + 1 = 3*(k:ℤ)^2 := by exact_mod_cast bad
  have e : 3*(2*(k:ℤ))^2 - (2*(u:ℤ)+1)^2 = 3 := by
    linear_combination -4*h
  have y := pell_gap (p:=2849533762217005969423814659495539159748916737)
    (q:=1645179084680915450976475899442387834431551584)
    (by decide) (by decide) (by omega) (by decide) e (by omega)
  omega

theorem pell_exclusion {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (he : n+1=u^3) (hi : 2^910 ≤ weight (n+1)) :
    ∀ k : ℕ, u^2+u+1 ≠ k^2 ∧ u^2+u+1 ≠ 3*k^2 := by
  have low : 2^151 < u := by
    have dv := CubeTail366.cube_weight_dvd (Nat.succ_pos n) (x:=u) (d:=1) (by simpa)
    rw [one_pow,mul_one] at dv
    have le := hi.trans (Nat.le_of_dvd (by positivity) dv)
    change 2^910 ≤ (n+1)^2 at le
    rw [he] at le
    by_contra! small
    exact (by decide : ¬(2:ℕ)^910 ≤ ((2^151)^3)^2)
      (le.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left small 3) 2))
  have high : u < 2^152 := by
    have hg : Nat.Full 3 (n+1) := he.symm ▸ Paired366.power_full u 3
    have ub : n+1 < 2^456 := lt_of_le_of_lt (le_max_left _ _)
      (Consecutive366.uniform (Nat.succ_pos n) hn (.inl rfl) hg hf)
    rw [he] at ub
    by_contra! large
    exact ub.not_ge ((by decide : (2:ℕ)^456 ≤ (2^152)^3).trans
      (Nat.pow_le_pow_left large 3))
  intro k
  refine ⟨?_,no_three_square low high k⟩
  intro h
  rcases le_or_gt k u with t | t
  · linarith only [h,Nat.pow_le_pow_left t 2]
  · have a : 0 < u := by omega
    linarith only [h,a,Nat.pow_le_pow_left t 2]

end Factor366
#print axioms Factor366.pell_gap
#print axioms Factor366.no_three_square
#print axioms Factor366.pell_exclusion
