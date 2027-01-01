import A6Data

noncomputable section
open Finset Real MeasureTheory
namespace Erdos366.A6.Bands

/- The last step of Lemma 5.11, Spectral.tex lines 5539–5549. -/

private lemma log_integrable_left (a b d : ℝ) :
    IntervalIntegrable (fun u => log (d - u)) volume a b := by
  have h : IntervalIntegrable log volume (d - a) (d - b) := intervalIntegral.intervalIntegrable_log'
  simpa only [sub_sub_cancel] using h.comp_sub_left d

/-- The contribution of one pair of signed intervals, including both reading orders. -/
private lemma log_interaction {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (b * log ((d - b) / (c - b)) - a * log ((d - a) / (c - a))) +
    (d * log ((d - a) / (d - b)) - c * log ((c - a) / (c - b))) =
      ∫ u in a..b, ∫ v in c..d, (1 : ℝ) / (v - u) := by
  have h : (∫ u in a..b, ∫ v in c..d, (1 : ℝ) / (v - u)) =
      ∫ u in a..b, log (d - u) - log (c - u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab.le] at hu
    have hc := sub_pos.mpr (hu.2.trans_lt hbc)
    have hd := sub_pos.mpr (hu.2.trans_lt (hbc.trans hcd))
    exact (intervalIntegral.integral_comp_sub_right (a := c) (b := d)
      (fun v : ℝ => 1 / v) u).trans ((integral_one_div_of_pos hc hd).trans (log_div hd.ne' hc.ne'))
  have hca := sub_pos.mpr (hab.trans hbc)
  have hcb := sub_pos.mpr hbc
  have hda := sub_pos.mpr ((hab.trans hbc).trans hcd)
  have hdb := sub_pos.mpr (hbc.trans hcd)
  rw [h, intervalIntegral.integral_sub (log_integrable_left a b d) (log_integrable_left a b c),
    intervalIntegral.integral_comp_sub_left log d, intervalIntegral.integral_comp_sub_left log c,
    integral_log, integral_log, log_div hdb.ne' hcb.ne', log_div hda.ne' hca.ne',
    log_div hda.ne' hdb.ne', log_div hca.ne' hcb.ne']
  ring

variable {ι : Type} [LinearOrder ι] (s : Bands ι)

private def log_left (i j : ι) : ℝ :=
  s.b i * log ((s.b i - s.a j) / (s.b i - s.b j)) -
  s.a i * log ((s.a i - s.a j) / (s.a i - s.b j))

private def log_right (i j : ι) : ℝ :=
  s.b i * log ((s.b j - s.b i) / (s.a j - s.b i)) -
  s.a i * log ((s.b j - s.a i) / (s.a j - s.a i))

variable [Fintype ι]

private lemma log_product (i : ι) (x : ℝ) (ha : s.a i ≤ x) (hb : x ≤ s.b i) :
    log (s.m i *
      (∏ j ∈ univ.filter (· < i), (x - s.a j) / (x - s.b j)) *
      (∏ j ∈ univ.filter (i < ·), (s.b j - x) / (s.a j - x))) =
    log (s.m i) +
      (∑ j ∈ univ.filter (· < i), log ((x - s.a j) / (x - s.b j))) +
      (∑ j ∈ univ.filter (i < ·), log ((s.b j - x) / (s.a j - x))) := by
  have hm : s.m i ≠ 0 := (sub_pos.mpr (s.width i)).ne'
  have hl : ∀ j ∈ univ.filter (· < i), (x - s.a j) / (x - s.b j) ≠ 0 := by
    intro j hj
    have h := (s.sep (mem_filter.mp hj).2).trans_le ha
    exact (div_pos (sub_pos.mpr ((s.width j).trans h)) (sub_pos.mpr h)).ne'
  have hr : ∀ j ∈ univ.filter (i < ·), (s.b j - x) / (s.a j - x) ≠ 0 := by
    intro j hj
    have h := hb.trans_lt (s.sep (mem_filter.mp hj).2)
    exact (div_pos (sub_pos.mpr (h.trans (s.width j))) (sub_pos.mpr h)).ne'
  have hl' := prod_ne_zero_iff.mpr hl
  rw [log_mul (mul_ne_zero hm hl') (prod_ne_zero_iff.mpr hr), log_mul hm hl',
    log_prod hl, log_prod hr]

private lemma log_single (i : ι) :
    s.b i * log (s.F i) - s.a i * log (s.Frev i) =
      s.m i * log (s.m i) +
      (∑ j ∈ univ.filter (· < i), s.log_left i j) +
      (∑ j ∈ univ.filter (i < ·), s.log_right i j) := by
  rw [F, Frev, s.log_product i (s.b i) (s.width i).le le_rfl,
    s.log_product i (s.a i) le_rfl (s.width i).le]
  simp only [log_left, log_right, sum_sub_distrib, mul_add, mul_sum, m]
  ring

/-- The two families of pivots recover twice the exact logarithmic cost. -/
theorem log_formula :
    ∑ i, (s.b i * Real.log (s.F i) - s.a i * Real.log (s.Frev i)) = 2 * s.P0 := by
  have hl : (∑ i, ∑ j ∈ univ.filter (· < i), s.log_left i j) =
      ∑ i, ∑ j ∈ univ.filter (i < ·), s.log_left j i := by
    simp only [sum_filter]
    rw [sum_comm]
  have hp : (∑ i, ∑ j ∈ univ.filter (i < ·), s.pair i j) =
      (∑ i, ∑ j ∈ univ.filter (i < ·), s.log_right i j) +
      (∑ i, ∑ j ∈ univ.filter (i < ·), s.log_left j i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    exact (log_interaction (s.width i) (s.sep (mem_filter.mp hj).2) (s.width j)).symm
  simp only [s.log_single, sum_add_distrib, hl, P0, hp]
  ring

#print axioms log_integrable_left
#print axioms log_interaction
#print axioms log_product
#print axioms log_single
#print axioms log_formula

end Erdos366.A6.Bands
