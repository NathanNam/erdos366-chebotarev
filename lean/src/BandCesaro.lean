import PulsePNTConsequence
open Filter MeasureTheory Chebyshev Finset
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Global366.PulsePNT

/-- Continuous Cesàro mean on the half-line. Only local integrability is needed. -/
theorem mean_zero {f : ℝ → ℝ}
    (hi : ∀ x : ℝ, 1 ≤ x → IntervalIntegrable f volume 1 x)
    (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (∫ t in (1:ℝ)..x, f t) / x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h _ (half_pos he))
  let a : ℝ := max 1 b
  have ha : 1 ≤ a := le_max_left _ _
  let L := ∫ t in (1:ℝ)..a, f t
  have hs : Tendsto (fun x : ℝ => L / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop a,Metric.tendsto_nhds.mp hs _ (half_pos he)] with x hx hL
  have hx0 := zero_lt_one.trans_le (ha.trans hx)
  have hb' : ‖∫ t in a..x, f t‖ ≤ (ε/2) * x := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε/2) ?_) ?_
    · intro t ht
      have hl' : b ≤ t := (le_max_right 1 b).trans (by
        rw [Set.uIoc_of_le hx] at ht
        exact ht.1.le)
      simpa using (hb t hl').le
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      nlinarith

  have hm : |(∫ t in a..x, f t) / x| ≤ ε/2 := by
    rw [abs_div,abs_of_pos hx0,div_le_iff₀ hx0]
    exact hb'
  simp only [Real.dist_eq,sub_zero] at hL ⊢
  have hf := (hi a ha).symm.trans (hi x (ha.trans hx))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a ha) hf,add_div]
  exact lt_of_le_of_lt (abs_add_le ..) ((add_lt_add_of_lt_of_le hL hm).trans_eq (add_halves ε))

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms mean_zero
