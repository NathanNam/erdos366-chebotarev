import BandConstantBase
import Mathlib.Analysis.SpecialFunctions.Stirling
open Filter MeasureTheory Chebyshev Finset
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Global366.PulsePNT

theorem stirling_log_limit :
    Tendsto (fun n : ℕ => Real.log (Nat.factorial n) / n - Real.log n)
      atTop (𝓝 (-1)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have hl : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg := ((tendsto_const_nhds (x:=Real.log 2)).div_atTop hn).add (hl.comp hn)
  have hh := (hs.div_atTop hn).add (hg.div_const 2)
  have hd := hh.sub_const 1
  norm_num at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [Stirling.log_stirlingSeq_formula, Real.log_div hn' (Real.exp_pos 1).ne',
    Real.log_exp, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hn']
  field_simp
  ring


theorem firstRows_limit (hp : PNT) (K : ℕ) :
    Tendsto (fun N : ℕ => firstRows N K / N) atTop (𝓝 (↑(_root_.harmonic K) : ℝ)) := by
  unfold firstRows _root_.harmonic
  simp only [sum_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine tendsto_finsetSum (f:=fun k : ℕ => fun N : ℕ =>
    ψ ((N:ℝ)/(k+1:ℕ)) / N) _ ?_
  intro k _
  have hk : 0 < ((k+1:ℕ):ℝ) := by positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := hp.comp (hn.atTop_div_const hk)
  have hd := he.div_const ((k+1:ℕ):ℝ)
  rw [one_div] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  simp only [Function.comp_apply]
  field_simp

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms stirling_log_limit
#print axioms firstRows_limit
