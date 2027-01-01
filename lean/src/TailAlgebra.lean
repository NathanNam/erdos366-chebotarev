import TailBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem pole_cancel (hl : 2 < M) (d : Pulse M) {v : ℝ} (hv : 1 ≤ v) :
    ((hiRate d*v)*Real.log (hiRate d*v)-hiRate d*v)/M -
    ((loRate d*v)*Real.log (loRate d*v)-loRate d*v)/M -
    ((widthRate d*v)*Real.log (widthRate d*v)-widthRate d*v) +
    Real.log M / ((M:ℝ)-1) * (widthRate d*v) = leading d*v := by
  obtain ⟨hb,hab,_,hc,_⟩ := rate_bounds hl d
  have hp := (zero_lt_one.trans_le hv).ne'
  rw [Real.log_mul (hb.trans hab).ne' hp,Real.log_mul hb.ne' hp,Real.log_mul hc.ne' hp]
  unfold leading xlog
  rw [width_eq]
  ring

/-- The main coefficient also occurs in the integral of the label mean. -/
theorem mean_cancel (hl : 2 < M) (d : Pulse M) :
    ((xlog (hiRate d) - xlog (loRate d)) -
      (xlog (hiRate d / M) - xlog (loRate d / M))) / ((M:ℝ)-1)
      - xlog (widthRate d) = leading d := by
  have hm : (1:ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hn := (zero_lt_one.trans hm).ne'
  have he := (sub_pos.mpr hm).ne'
  obtain ⟨hb,hab,_⟩ := rate_bounds hl d
  unfold leading xlog
  rw [Real.log_div (hb.trans hab).ne' hn,Real.log_div hb.ne' hn,width_eq]
  field_simp
  ring

theorem mean_basis (hl : 2 < M) (d : Pulse M) (a b c e f X : ℝ) :
    (((a-hiRate d*X) - (b-loRate d*X)) -
      ((c-hiRate d/M*X) - (e-loRate d/M*X))) / ((M:ℝ)-1)
      - (f-widthRate d*X) = ((a-b)-(c-e))/((M:ℝ)-1)-f := by
  have hm : (1:ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hn := (zero_lt_one.trans hm).ne'
  have he := (sub_pos.mpr hm).ne'
  rw [width_eq]
  field_simp
  ring

theorem round_difference (hl : 2 < M) (d : Pulse M) {v : ℝ} (hv : 1 ≤ v) :
    |(((topN d v/M:ℕ):ℝ) - ((botN d v/M:ℕ):ℝ)) - widthRate d*v| ≤ 1 := by
  obtain ⟨hb,hab,_⟩ := rate_bounds hl d
  have ha := hb.trans hab
  have hp := zero_lt_one.trans_le hv
  rw [top_div,bot_div,width_eq,sub_div,sub_mul]
  have up := Nat.floor_le (show 0 ≤ hiRate d / M * v by positivity)
  have lo := Nat.floor_le (show 0 ≤ loRate d / M * v by positivity)
  have up' := Nat.lt_floor_add_one (hiRate d / M * v)
  have lo' := Nat.lt_floor_add_one (loRate d / M * v)
  rw [abs_le]
  constructor <;> linarith

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pole_cancel
#print axioms mean_cancel
#print axioms mean_basis
#print axioms round_difference
