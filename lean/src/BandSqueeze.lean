import BandAbel
import Mathlib.Analysis.SpecificLimits.Basic
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT

/-- Removing the floor changes the logarithm by a term tending to zero. -/
theorem harmonic_real_of_nat {L : ℝ}
    (h : Tendsto (fun n : ℕ => harmonic n - Real.log n) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => harmonic x - Real.log x) atTop (𝓝 L) := by
  have hn := h.comp (tendsto_nat_floor_atTop (α := ℝ))
  have ht : Tendsto (fun x : ℝ => Real.log ((⌊x⌋₊:ℝ)/x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using
      (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp
        (tendsto_nat_floor_div_atTop (R := ℝ))
  have hu := hn.add ht
  rw [add_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h₁ : 0 < x := zero_lt_one.trans_le hx
  have h₂ : 0 < (⌊x⌋₊:ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr hx
  have he : harmonic (⌊x⌋₊:ℝ) = harmonic x := by simp [harmonic]
  simp only [Function.comp_apply, he, Real.log_div h₂.ne' h₁.ne']
  ring

/-- Squeeze with independent truncation parameter K. The limiting central
values tend to minus Euler's constant and the limiting widths 1/K tend to zero. -/
theorem scalar_squeeze (h : ∀ K : ℕ, 0 < K → ∃ F G : ℕ → ℝ,
    Tendsto F atTop (𝓝 (Real.log K - (_root_.harmonic K:ℝ))) ∧
    Tendsto G atTop (𝓝 ((K:ℝ)⁻¹)) ∧
    ∀ᶠ n : ℕ in atTop, |harmonic n - Real.log n - F n| ≤ G n) :
    ScalarInput := by
  apply harmonic_real_of_nat
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/4 := by linarith
  have hc : Tendsto (fun k : ℕ => Real.log k - (_root_.harmonic k:ℝ)) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    simpa only [neg_sub] using Real.tendsto_harmonic_sub_log.neg
  have hw : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨K,hK,hcK,hwK⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((Metric.tendsto_nhds.mp hc) (ε/4) he).and
      (hw.eventually (gt_mem_nhds he)))).exists
  obtain ⟨F,G,hF,hG,hb⟩ := h K hK
  have hg : (K:ℝ)⁻¹ < ε/2 := lt_trans hwK (by linarith)
  filter_upwards [hb,(Metric.tendsto_nhds.mp hF) (ε/4) he,
    hG.eventually (gt_mem_nhds hg)] with n hn hFn hGn
  rw [← Real.dist_eq] at hn
  refine (dist_triangle _ (F n) _).trans_lt ?_
  exact add_lt_add_of_lt_of_le (hn.trans_lt hGn)
    ((dist_triangle _ _ _).trans (add_le_add hFn.le hcK.le)) |>.trans_eq (by ring)

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms harmonic_real_of_nat
#print axioms scalar_squeeze
