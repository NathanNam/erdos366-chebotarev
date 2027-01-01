import ProgCountAvg
import ProgLinear
import ProgMultiple

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M b q : ℕ}

def exc (M A q : ℕ) : ℝ :=
  if M ∣ q then ((A/q : ℕ):ℝ) - ((A/q/M : ℕ):ℝ) else 0

theorem pulse_mean (hm : M.Prime) (hl : 2 < M) (d : Pulse M) {v : ℝ} (hv : 0 < v)
    (hq : 0 < q) :
    avg M (tableSample (fullPulse d) (v/q)) =
      ((((topN d v/q:ℕ):ℝ) - ((botN d v/q:ℕ):ℝ)) -
       (((topN d v/q/M:ℕ):ℝ) - ((botN d v/q/M:ℕ):ℝ))) / ((M:ℝ)-1)
       - ((baseN d v/q:ℕ):ℝ) := by
  have he : avg M (tableSample (fullPulse d) (v/q)) = avg M (fun a =>
      tally M (residue d a) (botN d v/q) (topN d v/q) - ((baseN d v/q:ℕ):ℝ)) :=
    avg_ext fun _ ha => pulse_scaled hm hl d ha hv hq
  rw [he,avg_minus _ _ (fun _ => ((baseN d v/q:ℕ):ℝ)),avg_flat hm,
    tally_avg hm d (Nat.div_le_div_right (count_floor_bounds hl d hv).1)]

theorem one_column (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hb : b ∈ Ico 1 M) {v : ℝ} (hv : 0 < v) (hq : 0 < q) :
    column M q b (tableSample (fullPulse d) (v/q)) =
      divisorCount M (residue d b) (botN d v) (topN d v) q -
      ((baseN d v/q:ℕ):ℝ) + (exc M (topN d v) q - exc M (botN d v) q) / ((M:ℝ)-1) := by
  by_cases hc : M ∣ q
  · rw [column,ite_eq_left hc,pulse_mean hm hl d hv hq,
      exceptional_zero hm hc d hb,exc,exc,ite_eq_left hc,ite_eq_left hc]
    ring
  · rw [column,ite_eq_right hc,tableSample,pulse_scaled hm hl d (back_mem hm hc hb) hv hq,
      scaled_tally hm hq hc d hb,exc,exc,ite_eq_right hc,ite_eq_right hc,sub_self,zero_div,add_zero]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms exc
#print axioms pulse_mean
#print axioms one_column
