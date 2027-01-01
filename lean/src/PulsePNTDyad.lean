import Mathlib.NumberTheory.Chebyshev
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT

/-- Contraction at dilated arguments needs only local boundedness on a base strip. -/
theorem dyadic_zero {e : ℝ → ℝ}
    (hc : ∀ b : ℝ, 1 ≤ b → ContinuousOn e (Icc 1 b))
    (h : Tendsto (fun x => e x - e (x/2)/2) atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  simp only [Real.dist_eq,sub_zero] at h ⊢
  intro ε hε
  obtain ⟨t,ht⟩ := eventually_atTop.1 (h (ε/4) (by positivity))
  let a := max t 1
  have ha : 1 ≤ a := le_max_right _ _
  have hp : 0 < a := zero_lt_one.trans_le ha
  have step (x : ℝ) (hx : a ≤ x) : |e x| ≤ ε/4 + |e (x/2)|/2 := by
    have h' := ht x ((le_max_left _ _).trans hx)
    have ht' := abs_sub_le (e x) (e (x/2)/2) 0
    rw [sub_zero,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht'
    exact ht'.trans (by gcongr)
  obtain ⟨c,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc (2*a) (by linarith))
  let A := max c ε
  have hA : ε ≤ A := le_max_right _ _
  have bound (n : ℕ) : ∀ x, a ≤ x → x ≤ (2:ℝ)^n*(2*a) → |e x| ≤ A := by
    induction n with
    | zero =>
      intro x hx hl
      rw [pow_zero,one_mul] at hl
      simpa only [Real.norm_eq_abs] using
        (hc' x ⟨ha.trans hx,hl⟩).trans (le_max_left c ε)
    | succ n ih =>
      intro x hx hl
      by_cases hsmall : x ≤ 2*a
      · simpa only [Real.norm_eq_abs] using
          (hc' x ⟨ha.trans hx,hsmall⟩).trans (le_max_left c ε)
      rw [pow_succ] at hl
      have hh := ih (x/2) (by linarith) (by linarith)
      linarith only [step x hx,hh,hA,hε]
  have base : ∀ᶠ x in atTop, |e x| ≤ A := by
    filter_upwards [eventually_ge_atTop a] with x hx
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually (eventually_ge_atTop (x/(2*a)))).exists
    exact bound n x hx ((div_le_iff₀ (by positivity)).mp hn)
  have geom (n : ℕ) : ∀ᶠ x in atTop, |e x| ≤ ε/2 + (1/2:ℝ)^n*A := by
    induction n with
    | zero =>
      filter_upwards [base] with x hx
      rw [pow_zero,one_mul]
      linarith only [hx,hε]
    | succ n ih =>
      have hd : Tendsto (fun x : ℝ => x/2) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      filter_upwards [eventually_ge_atTop a,hd.eventually ih] with x hx hi
      rw [pow_succ]
      linarith only [step x hx,hi]
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const A
  rw [zero_mul] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  change (1/2:ℝ)^n*A < ε/2 at hn
  filter_upwards [geom n] with x hx
  linarith only [hn,hx]

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms dyadic_zero
