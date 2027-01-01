import TailAlgebra
import TailLog

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M b : ℕ}

theorem exception_error (hl : 2 < M) (d : Pulse M) {v : ℝ} (hv : 1 ≤ v) :
    |Real.log M / ((M:ℝ)-1) * (((topN d v/M:ℕ):ℝ) - ((botN d v/M:ℕ):ℝ)) -
      Real.log M / ((M:ℝ)-1) * (widthRate d*v)| ≤ 1 := by
  have hm : (1:ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hp := sub_pos.mpr hm
  have hh : 0 ≤ Real.log M / ((M:ℝ)-1) := div_nonneg (Real.log_nonneg hm.le) hp.le
  rw [← mul_sub,abs_mul,abs_of_nonneg hh]
  exact (mul_le_of_le_one_right hh (round_difference hl d hv)).trans
    ((div_le_one hp).mpr (Real.log_le_sub_one_of_pos (zero_lt_one.trans hm)))

theorem response_error (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hb : b ∈ Ico 1 M) {v : ℝ} (hv : 1 ≤ v) :
    |H d b v - leading d * v| ≤ 3*Real.log v + 3 := by
  have hp := zero_lt_one.trans_le hv
  obtain ⟨hr,hr'⟩ := count_index hm d hb
  obtain ⟨hB,hBA,hA,hV,hV1⟩ := rate_bounds hl d
  have pA := hB.trans hBA
  have u1 := log_prefix hr hr' (mul_pos pA hp) hv (mul_le_of_le_one_left hp.le hA)
  have u2 := log_prefix hr hr' (mul_pos hB hp) hv
    (mul_le_of_le_one_left hp.le (hBA.le.trans hA))
  have u3 := log_factorial (mul_pos hV hp) hv (mul_le_of_le_one_left hp.le hV1)
  have u4 := exception_error hl d hv
  have hm' : (2:ℝ) < M := by exact_mod_cast hl
  have hc : 1/(M:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hm'.le
  rw [H,log_diff (count_floor_bounds hl d hp).1,← pole_cancel hl d hv]
  have line : baseN d v = ⌊widthRate d*v⌋₊ := rfl
  rw [top_eq,bot_eq,line]
  rw [top_eq,bot_eq] at u4
  rw [abs_le] at u1 u2 u3 u4 ⊢
  constructor <;> linarith only [u1,u2,u3,u4,hc]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms exception_error
#print axioms response_error
