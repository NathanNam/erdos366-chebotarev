import Tangent

/-! A two-breakpoint majorant for the middle interval at exact
    differential depth c-1. The plateau is constant between the two
    chosen breakpoints. Their geometric mean controls the slope. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Profile366 Fontaine93 Finset
open intervalIntegral Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {c w r l u : ℝ}

private theorem cost_interval (w a b l u : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (hl : 0 < l) (hlu : l ≤ u) (hb : ∀ x, g x ≤ a + b*x) :
    (∫ t in l..u, g (w/t)) ≤ (u-l)*a + b*w*log (u/l) := by
  have hu := hl.trans_le hlu
  have hi : IntervalIntegrable (fun t => b*(w/t)) MeasureTheory.volume l u :=
    (continuousOn_const.mul (continuousRatio w hl hu)).intervalIntegrable
  have hj : IntervalIntegrable (fun t => g (w/t)) MeasureTheory.volume l u :=
    (hg.comp_continuousOn (continuousRatio w hl hu)).intervalIntegrable
  refine le_trans (integral_mono_on hlu hj
    ((intervalIntegrable_const (c:=a)).add hi) (fun t _ => hb (w/t))) ?_
  rw [integral_add intervalIntegrable_const hi, integral_const,smul_eq_mul,integral_const_mul]
  simp only [div_eq_mul_inv w]
  rw [integral_const_mul,integral_inv_of_pos hl hu, mul_assoc b w]

theorem tangent_plateau (c w : ℝ) (hl : 4/15 ≤ l) (hlu : l ≤ u) (hu : u ≤ 4/5)
    (hr : 0 < r) (he : l*u = r*r) :
    bands (G c) (H c (c-1)) w ≤ (l+u-7/15)*c - (u-l) + rateLog r*w := by
  have hlp : 0 < l := by linarith
  have hup := hlp.trans_le hlu
  have hh : Continuous (H c (c-1)) := by unfold H; fun_prop
  have left := cost_interval w c (-1/2) (1/5) (4/15) (g_continuous c)
    (by norm_num) (by norm_num) (fun x => (min_le_right ..).trans (by linarith))
  have mid1 := cost_interval w (2*c) (-1) (4/15) l hh (by norm_num) hl
    (fun x => (min_le_right ..).trans ((min_le_right ..).trans (by linarith)))
  have mid2 := cost_interval w (c-1) 0 l u hh hlp hlu
    (fun x => (min_le_right ..).trans ((min_le_left ..).trans (by linarith)))
  have mid3 := cost_interval w 0 1 u (4/5) hh hup hu
    (fun x => (min_le_left ..).trans (by linarith))
  have right := cost_interval w 0 (1/2) (4/5) 1 (g_continuous c)
    (by norm_num) (by norm_num) (fun x => (min_le_left ..).trans (by linarith))
  have hi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      IntervalIntegrable (fun t => H c (c-1) (w/t)) MeasureTheory.volume a b :=
    (hh.comp_continuousOn (continuousRatio w ha hb)).intervalIntegrable
  have heq : -log (l/(4/15))+log ((4/5)/u) = -log (r/(4/15))+log ((4/5)/r) := by
    have ht := congrArg log he
    rw [log_mul hlp.ne' hup.ne',log_mul hr.ne' hr.ne'] at ht
    rw [log_div hlp.ne' (by norm_num),log_div (by norm_num) hup.ne',
      log_div hr.ne' (by norm_num),log_div (by norm_num) hr.ne']
    linarith only [ht]
  rw [bands,← integral_add_adjacent_intervals (hi (by norm_num : (0:ℝ)<4/15) hup)
    (hi hup (by norm_num : (0:ℝ)<4/5)),
    ← integral_add_adjacent_intervals (hi (by norm_num : (0:ℝ)<4/15) hlp) (hi hlp hup),rateLog]
  linarith only [left,mid1,mid2,mid3,right,congrArg (fun x => x*w) heq]

end
end Global366
#print axioms Global366.tangent_plateau
