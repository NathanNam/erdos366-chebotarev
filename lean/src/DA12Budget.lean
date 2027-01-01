import DA12Volume
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

theorem product_bound {k H : ℕ} {G L : ℝ} (hg : 100 ≤ G) (hk : (k:ℝ)+1 ≤ G)
    (g : exp L = G) (hl : 10 ≤ L) (hH : (H:ℝ) ≤ G^4) {m : Circles k → ℕ}
    (hi : ∀ i, mesh L*m i ≤ target k G L i+1) :
    (cutoff H m:ℝ) ≤ exp ((exponent k:ℝ)*L^2) := by
  have ge : G ≤ exp (L^2) := g ▸ (exp_le_exp.mpr (show L ≤ L^2 by nlinarith only [hl]))
  have he := hg.trans ge
  have bound : (↑(∏ i, m i):ℝ) ≤ (exp (L^2)^12)^(k+2) := by
    rw [Nat.cast_prod]
    apply le_trans (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
      (fun i _ => modulus_bound hg hk g hl i (hi i)))
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin]
  have one : 1 ≤ G := by linarith
  have list : (↑(2*H+1):ℝ) ≤ exp (L^2)^5 := by
    apply le_trans _ (pow_le_pow_left₀ (by linarith only [one]) ge 5)
    push_cast
    nlinarith only [hH,one_le_pow₀ (n:=4) one,mul_le_mul_of_nonneg_right hg
      (show 0 ≤ G^4 by positivity)]
  rw [cutoff,Nat.cast_mul,exp_nat_mul,exponent,pow_add,pow_mul]
  exact mul_le_mul list bound (Nat.cast_nonneg _) (by positivity)

/-- The total drift remains below one mesh throughout the list, even
using the unreduced upper bound on every quotient. -/
theorem room {L : ℝ} {B : ℕ} (hl : 100 ≤ L) (hb : (B:ℝ)+2 ≤ L) :
    exp ((B:ℝ)*L^2) * halo L < mesh L := by
  have c : 100 < exp (L^2) := by nlinarith only [hl,add_one_le_exp (L^2)]
  have d : exp ((B:ℝ)*L^2 - L^3) ≤ exp (-(L^2) - L^2) := by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg L)]
  unfold halo mesh
  rw [← exp_add,← sub_eq_add_neg]
  rw [exp_sub] at d -- keep the same form below
  rw [exp_sub]
  apply lt_of_le_of_lt d
  rw [exp_sub]
  exact div_lt_div_of_pos_left (exp_pos _) (by norm_num) c

theorem big_gap {G L : ℝ} {k : ℕ} {m : Circles k → ℕ} (hg : 100 ≤ G)
    (pos : ∀ i, 0 < m i) (lo : G^6 ≤ mesh L * m none) :
    4*G ≤ mesh L*(↑(∏ i, m i):ℝ) := by
  have ge : 1 ≤ G := by linarith
  have a : 4*G ≤ G^6 := by
    apply le_trans _ (pow_le_pow_right₀ ge (show 2 ≤ 6 by norm_num))
    nlinarith only [hg]
  have b : m none ≤ ∏ i, m i := by
    apply Nat.le_of_dvd (Finset.prod_pos (fun i _ => pos i))
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ none)
  exact (a.trans lo).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast b) (mesh_pos _).le)

end
end Erdos366.Phases
