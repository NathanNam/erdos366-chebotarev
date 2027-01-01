import DA12Targets
import DA12Simultaneous

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- Exponent in the bound exp(B L²) on all grid indices.
It depends on the symbol count alone. -/
def exponent (k : ℕ) := 5 + 12*(k+2)

theorem target_bound {k : ℕ} {G L : ℝ} (hg : 100 ≤ G) (hk : (k:ℝ)+1 ≤ G)
    (hl : 0 ≤ L) (lg : L ≤ G) (i : Circles k) : target k G L i + 1 ≤ G^10 := by
  have h1 : 1 ≤ G := by linarith
  have t : target k G L i ≤ G^9 := by
    cases i with
    | none => exact pow_le_pow_right₀ h1 (by norm_num : 6 ≤ 9)
    | some s =>
      have sp : (s.val:ℝ)+1 ≤ G :=
        le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ s.isLt) :
          (s.val:ℝ)+1 ≤ ↑k+1) hk
      rw [pow_succ',target]
      exact mul_le_mul sp (pow_le_pow_left₀ hl lg 8) (by positivity) (by linarith)
  have hp := one_le_pow₀ (n:=9) h1
  nlinarith only [t,hp,mul_le_mul_of_nonneg_right hg (show 0 ≤ G^9 by linarith only [hp])]

theorem modulus_bound {k : ℕ} {G L : ℝ} (hg : 100 ≤ G) (hk : (k:ℝ)+1 ≤ G)
    (g : exp L = G) (hl : 10 ≤ L) (i : Circles k) {m : ℕ}
    (hi : mesh L*m ≤ target k G L i+1) : (m:ℝ) ≤ exp (L^2)^12 := by
  have ge : G ≤ exp (L^2) := g ▸ (exp_le_exp.mpr (show L ≤ L^2 by nlinarith only [hl]))
  have lg : L ≤ G := by linarith only [g,add_one_le_exp L]
  have le := hi.trans (target_bound hg hk (by linarith only [hl]) lg i)
  have c : 100 ≤ exp (L^2) := hg.trans ge
  have bound := le.trans (pow_le_pow_left₀ (by linarith only [hg]) ge 10)
  apply le_of_mul_le_mul_left _ (mesh_pos L)
  apply le_trans bound
  unfold mesh
  rw [exp_neg,inv_eq_one_div]
  have e := exp_pos (L^2)
  have eq : 1 / exp (L^2) / 100 * exp (L^2)^12 = exp (L^2)^11 / 100 := by
    field_simp
  rw [eq]
  nlinarith only [mul_le_mul_of_nonneg_right c (show 0 ≤ exp (L^2)^10 by positivity)]

end
end Erdos366.Phases
