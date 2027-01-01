import FullCred

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open Real
noncomputable section
set_option autoImplicit false

/-- A positive contribution requires the penalty to be below the log width. -/
theorem cheap {F : Spectral.Flag} {q g : ℝ} {hq : 1<q} (hu : q ≤ 4)
    (h : Credible F (hex.penalty F) q hq g) (hg : 0<g) :
    hex.penalty F < Real.log 4 := by
  have hb : F.psi (freq q hq) ≤ log q * F.w := by
    rw [psi_freq]
    calc
      _ ≤ ∫ _t in -log q..0, F.w :=
        intervalIntegral.integral_mono_on (neg_nonpos.mpr (log_pos hq).le)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          intervalIntegrable_const (fun _ _ ↦ min_le_left ..)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, neg_neg]
  by_contra! bad
  have hw := mul_le_mul_of_nonneg_right
    ((log_le_log (zero_lt_one.trans hq) hu).trans bad) F.w_nonneg
  rw [mul_comm (hex.penalty F)] at hw
  exact (mul_pos (sub_pos.mpr hq) hg).not_ge (h.gain.trans (sub_nonpos.mpr (hb.trans hw)))

/-- Complete the square in either coordinate of the hexagonal form. -/
theorem small_coords (F : Spectral.Flag) (h : hex.penalty F < Real.log 4)
    (i : Fin 2) : |F.α i| ≤ (4:ℤ) := by
  rw [hex.penalty_eq] at h
  have hu : hex.Q (fun j ↦ F.α j) < 4^2 := by
    apply (log_lt_log_iff (hex.Q_pos (F.α_ne_zero (R:=ℂ))) (by positivity)).mp
    rw [log_pow]
    push_cast
    linarith
  rw [hex.Q_alpha, div_lt_iff₀ hex.D_pos] at hu
  have hs := hex.D_sq
  norm_num [Shape.e] at hs hu
  have hd : hex.D < 15/8 := by nlinarith
  have hh : (F.α i:ℝ)^2 < 20 := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · nlinarith [sq_nonneg ((F.α 0:ℝ) + 2*(F.α 1:ℝ))]
    · nlinarith [sq_nonneg ((F.α 1:ℝ) + 2*(F.α 0:ℝ))]
  have hi : (F.α i)^2 < (20:ℤ) := by exact_mod_cast hh
  by_contra! big
  have lo : 5 ≤ |F.α i| := by omega
  nlinarith [sq_abs (F.α i)]

theorem target_small (F : Spectral.Flag) (b : Bool)
    (h : hex.penalty F = hex.weightLog b) (i : Fin 2) : |F.α i| ≤ (4:ℤ) := by
  apply small_coords F _ i
  rw [h]
  cases b <;> simp only [weightLog] <;> beal_num

end
end Full366

#print axioms Full366.cheap
#print axioms Full366.small_coords
#print axioms Full366.target_small
