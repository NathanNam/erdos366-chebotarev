import TailAxisBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M : ℕ}

theorem response_below (hl : 2 < M) (d : Pulse M) (b : ℕ) {v : ℝ}
    (hv : 0 < v) (hv1 : v < 1) : H d b v = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := count_floor_bounds hl d hv
  have ht : topN d v = 0 := Nat.eq_zero_of_le_zero
    (h₃.trans (Nat.floor_eq_zero.mpr hv1).le)
  have ha : botN d v = 0 := Nat.eq_zero_of_le_zero (h₁.trans ht.le)
  have hc : baseN d v = 0 := Nat.eq_zero_of_le_zero (h₂.trans ht.le)
  simp [H,logSegment,segment,ht,ha,hc]

theorem errAxis_measurable (d : Pulse M) (b : ℕ) : Measurable (errAxis d b) := by
  have ht : Measurable (topN d) := (measurable_id.div_const _).nat_floor
  have ha : Measurable (botN d) := (measurable_id.div_const _).nat_floor
  have hc : Measurable (baseN d) := (measurable_const.mul measurable_id).nat_floor
  have hh : Measurable (H d b) := by
    let f := fun p : (ℕ × ℕ) × ℕ =>
      logSegment M (residue d b) p.1.1 p.1.2 - Real.log (Nat.factorial p.2) +
        Real.log M / ((M:ℝ)-1) * (((p.1.2/M:ℕ):ℝ) - ((p.1.1/M:ℕ):ℝ))
    exact (measurable_of_countable (f := f)).comp ((ha.prodMk ht).prodMk hc)
  have hr : Measurable (remainder d b) := hh.sub (measurable_const.mul measurable_id)
  exact (measurable_id.neg.div_const _).exp.mul (hr.comp Real.measurable_exp)

theorem errAxis_left (hl : 2 < M) (d : Pulse M) (b : ℕ) {w : ℝ} (hw : w < 0) :
    errAxis d b w = -leading d * Real.exp (w/2) := by
  rw [errAxis,remainder,response_below hl d b (Real.exp_pos _) (Real.exp_lt_one_iff.mpr hw),
    show w/2 = -w/2+w by ring,Real.exp_add]
  ring

theorem errAxis_bound (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {b : ℕ} (hb : b ∈ Ico 1 M) (w : ℝ) :
    ‖errAxis d b w‖ ≤ (|leading d| + 12) * Real.exp (-|w|/4) := by
  rw [Real.norm_eq_abs]
  rcases lt_or_ge w 0 with hw|hw
  · rw [errAxis_left hl d b hw,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_neg hw]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)
  · have he := response_error hm hl d hb (Real.one_le_exp_iff.mpr hw)
    rw [Real.log_exp] at he
    rw [errAxis,remainder,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg hw]
    calc
      _ ≤ Real.exp (-w/2) * (12 * Real.exp (w/4)) := by
        exact mul_le_mul_of_nonneg_left (he.trans (by linarith [Real.add_one_le_exp (w/4)]))
          (Real.exp_pos _).le
      _ = 12 * Real.exp (-w/4) := by
        rw [mul_left_comm,← Real.exp_add,show -w/2 + w/4 = -w/4 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
        (Real.exp_pos _).le

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms response_below
#print axioms errAxis_measurable
#print axioms errAxis_left
#print axioms errAxis_bound
