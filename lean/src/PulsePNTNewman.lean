import PulsePNTLocal
import PulsePNTDyad
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT


/-- Newman's monotonicity argument, with the classical weighted integral as input. -/
theorem newman {L : ℝ} (h : Tendsto J atTop (𝓝 L)) : PNT := by
  rw [PNT, Metric.tendsto_nhds]
  intro ε hε
  let d := ε/2
  have hd : 0 < d := by unfold d; positivity
  have hg : 0 < d^2/(1+d)^2 := by positivity
  have hmul : Tendsto (fun x : ℝ => (1+d)*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hdelta := (h.comp hmul).sub h
  rw [sub_self] at hdelta
  have hsmall := Metric.tendsto_nhds.mp hdelta _ hg
  have hdiv : Tendsto (fun x : ℝ => x/(1+d)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),hsmall,hdiv.eventually hsmall] with x hx hu hl
  simp only [Real.dist_eq,Function.comp_apply,sub_zero] at hu hl ⊢
  rw [abs_lt] at hu hl ⊢
  have hex : (1+d)*(x/(1+d)) = x := mul_div_cancel₀ _ (by positivity)
  have hde : ε = 2*d := by unfold d; ring
  constructor
  · by_contra! hbad
    have H := lower_gap (x:=x/(1+d)) (by positivity) hd (by rw [hex]; linarith only [hde,hbad])
    exact hl.1.not_ge H
  · by_contra! hbad
    exact hu.2.not_ge (upper_gap hx hd (by linarith only [hde,hbad]))

theorem dyadic_iff {L : ℝ} :
    Tendsto (fun x => -J x/2 + J (x/2)/4) atTop (𝓝 L) ↔
      Tendsto J atTop (𝓝 (-4*L)) := by
  constructor
  · intro h
    have h0 : Tendsto (fun x => (J x + 4*L) - (J (x/2) + 4*L)/2) atTop (𝓝 0) := by
      convert (h.const_mul (-2)).add_const (2*L) using 1
      · ext x
        ring
      · ring_nf
    have h1 := dyadic_zero (e := fun x => J x + 4*L)
      (fun _ hb => (J_cont hb).add continuousOn_const) h0
    simpa only [add_sub_cancel_right,zero_sub,neg_mul] using h1.sub_const (4*L)
  · intro h
    have hd : Tendsto (fun x : ℝ => x/2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    convert (h.neg.div_const 2).add ((h.comp hd).div_const 4) using 1
    · rfl
    · congr 1
      ring

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms newman
#print axioms dyadic_iff
