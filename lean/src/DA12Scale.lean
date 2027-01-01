import DA12Moduli

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- Step size for rounding all phases. -/
def mesh (L : ℝ) := exp (-(L^2))/100
def halo (L : ℝ) := exp (-(L^3))
def high (L : ℝ) := 10 * exp (L^2/2+3*L)

theorem mesh_pos (L : ℝ) : 0 < mesh L := by unfold mesh; positivity

theorem mesh_one (L : ℝ) : mesh L ≤ 1 := by
  have h := exp_le_exp.mpr (show -(L^2) ≤ 0 by nlinarith only [sq_nonneg L])
  rw [exp_zero] at h
  unfold mesh
  linarith only [h]

theorem high_exact {G L : ℝ} (g : exp L = G) : mesh L * high L ^2 = G^6 := by
  have eq : 2*(L^2/2+3*L) + -(L^2) = (↑(6:ℕ):ℝ)*L := by push_cast;ring
  have h := congrArg Real.exp eq
  rw [Real.exp_add,show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,g] at h
  unfold mesh high
  linarith only [h]

/-- A slack factor 5 pays for both ceilings, uniformly in the fixed
number of symbols and its factorial once both are at most G. -/
theorem high_small {G L : ℝ} (g : exp L = G) (large : 10 ≤ L) :
    5 * mesh L * (high L+1) * G^2 ≤ 1 := by
  have u : exp (-(L^2)) * exp (L^2/2+3*L) * G^2 ≤ 1 := by
    rw [← g,← exp_nat_mul,← exp_add,← exp_add,exp_le_one_iff]
    push_cast
    nlinarith only [large]
  have v : exp (-(L^2)) * G^2 ≤ 1 := by
    rw [← g,← exp_nat_mul,← exp_add,exp_le_one_iff]
    push_cast
    nlinarith only [large]
  unfold mesh high
  linarith only [u,v]

theorem large_circle {G L : ℝ} (g : exp L = G) (large : 10 ≤ L) (hg : 1 ≤ G) :
    let h := ⌈high L⌉₊
    0 < h ∧ 5*mesh L*h*G^2 ≤ 1 ∧
    G^6 ≤ mesh L*(h:ℝ)^2 ∧ mesh L*(h:ℝ)^2 ≤ G^6+1 := by
  let h := ⌈high L⌉₊
  have ht := mesh_pos L
  have hu : 0 < high L := by unfold high; positivity
  have lo : high L ≤ h := Nat.le_ceil _
  have hi : (h:ℝ) ≤ high L + 1 := (Nat.ceil_lt_add_one hu.le).le
  have hp : 0 < h := by exact_mod_cast hu.trans_le lo
  have small : 5*mesh L*h*G^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (sq_nonneg G)).trans
      (high_small g large)
  have one : 5*mesh L*h ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hg)).trans small
  have eq := high_exact g
  refine ⟨hp,small,eq.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le lo 2) ht.le),?_⟩
  have a : (h:ℝ)^2 ≤ high L ^2 + 2*h := by
    nlinarith only [sq_nonneg ((h:ℝ) - high L - 1),lo,hi,
      mul_nonneg (show 0 ≤ high L+1-(h:ℝ) by linarith only [hi]) (show 0 ≤ (h:ℝ)+high L by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a ht.le,one,eq]

end
end Erdos366.Phases
