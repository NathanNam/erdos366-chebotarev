import ProgResponse

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M b : ℕ} {v : ℝ}

theorem segment_shift (hm : M.Prime) (j B A : ℕ) :
    (∑ n ∈ segment M j B A, Real.log ((n:ℝ)/M)) =
    logSegment M j B A - tally M j B A * Real.log M := by
  calc
    _ = ∑ n ∈ segment M j B A, (Real.log n - Real.log M) := by
      apply sum_congr rfl
      intro n hn
      have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le B) (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact Real.log_div (by positivity) (Nat.cast_ne_zero.mpr hm.ne_zero)
    _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,logSegment,tally]

theorem unscaled_mean (hm : M.Prime) (hl : 2 < M) (d : Pulse M) (hv : 0 < v) :
    avg M (tableSample (fullPulse d) v) =
      (((topN d v:ℝ) - (botN d v:ℝ)) -
       (((topN d v/M:ℕ):ℝ) - ((botN d v/M:ℕ):ℝ))) / ((M:ℝ)-1) - (baseN d v:ℝ) := by
  simpa only [Nat.cast_one,div_one,Nat.div_one] using pulse_mean hm hl d hv (show 0 < (1:ℕ) by decide)

theorem star_eq (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hb : b ∈ Ico 1 M) (hv : 0 < v) :
    Hstar d b v = H d b v - Real.log M *
      ((fullPulse d b v:ℝ) - avg M (tableSample (fullPulse d) v)) := by
  rw [Hstar,H,segment_shift hm,pulse_count hm hl d hb hv,unscaled_mean hm hl d hv]
  ring

theorem star_average (hm : M.Prime) (hl : 2 < M) (d : Pulse M) (Y : Profile ℕ) (hv : 0 < v) :
    avg M (fun b => (Y b v:ℝ) * Hstar d b v) =
      avg M (fun b => (Y b v:ℝ) * H d b v) - diagonal M (fullPulse d) Y v := by
  let f := fun b => (Y b v:ℝ) * H d b v
  let g := fun b => (fullPulse d b v:ℝ) * (Y b v:ℝ)
  let m := avg M (tableSample (fullPulse d) v)
  calc
    _ = avg M (fun b => f b - Real.log M * (g b - m * tableSample Y v b)) := by
      apply avg_ext
      intro b hb
      rw [star_eq hm hl d hb hv]
      unfold f g m
      simp only [tableSample]
      ring
    _ = _ := by
      rw [avg_minus _ f,avg_mul_left,avg_minus _ g,avg_mul_left]
      rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms segment_shift
#print axioms unscaled_mean
#print axioms star_eq
#print axioms star_average
