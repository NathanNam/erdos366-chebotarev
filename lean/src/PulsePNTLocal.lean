import Mathlib.NumberTheory.Chebyshev
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT

def discrepancy (x : ℝ) : ℝ := (ψ x - x)/x^2
def J (x : ℝ) : ℝ := ∫ t in (1:ℝ)..x, discrepancy t
def PNT : Prop := Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1)

theorem integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable discrepancy volume a b := by
  have hf : IntervalIntegrable (fun t => ψ t - t) volume a b :=
    psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable _ _)
  have hg : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (uIcc a b) :=
    (continuousOn_id.pow 2).inv₀ (fun t ht => (pow_pos ((lt_min ha hb).trans_le ht.1) 2).ne')
  unfold discrepancy
  simpa only [div_eq_mul_inv] using hf.mul_continuousOn hg

theorem J_cont {b : ℝ} (hb : 1 ≤ b) : ContinuousOn J (Icc 1 b) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (integrable zero_lt_one (zero_lt_one.trans_le hb)) left_mem_uIcc
  rwa [uIcc_of_le hb] at h

theorem J_sub (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    J b - J a = ∫ t in a..b, discrepancy t := by
  unfold J
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      (integrable zero_lt_one ha) (integrable ha hb)).symm

theorem upper_gap {x d : ℝ} (hx : 0 < x) (hd : 0 < d)
    (h : 1+2*d ≤ ψ x / x) :
    d^2/(1+d)^2 ≤ J ((1+d)*x)-J x := by
  let y := (1+d)*x
  have hy : 0 < y := by unfold y; positivity
  have hxy : x ≤ y := by unfold y; nlinarith
  have g := (le_div_iff₀ hx).mp h
  have g' : d^2/(1+d)^2 = (∫ _t in x..y, d*x/y^2) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    unfold y
    field_simp
    ring
  rw [g',J_sub x y hx hy]
  refine intervalIntegral.integral_mono_on hxy intervalIntegrable_const
    (integrable hx hy) ?_
  intro t ht
  have hl : d*x ≤ ψ t - t := by
    have ht' : t ≤ (1+d)*x := ht.2
    linarith only [g,ht',psi_mono ht.1]
  exact div_le_div₀ ((show 0 ≤ d*x by positivity).trans hl) hl
    (pow_pos (hx.trans_le ht.1) _) (pow_le_pow_left₀ (hx.trans_le ht.1).le ht.2 _)

theorem lower_gap {x d : ℝ} (hx : 0 < x) (hd : 0 < d)
    (h : ψ ((1+d)*x) / ((1+d)*x) ≤ 1-2*d) :
    J ((1+d)*x)-J x ≤ -(d^2/(1+d)^2) := by
  let y := (1+d)*x
  have hy : 0 < y := by unfold y; positivity
  have hxy : x ≤ y := by unfold y; nlinarith
  have g : ψ y ≤ (1-d)*x := by
    apply ((div_le_iff₀ hy).mp h).trans
    unfold y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hx.le
  have g' : -(d^2/(1+d)^2) = (∫ _t in x..y, -(d*x/y^2)) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    unfold y
    field_simp
    ring
  rw [g',J_sub x y hx hy]
  refine intervalIntegral.integral_mono_on hxy (integrable hx hy) intervalIntegrable_const ?_
  intro t ht
  have hl : d*x ≤ t - ψ t := by linarith only [g,ht.1,psi_mono ht.2]
  rw [le_neg,discrepancy,← neg_div,neg_sub]
  exact div_le_div₀ ((show 0 ≤ d*x by positivity).trans hl) hl
    (pow_pos (hx.trans_le ht.1) _) (pow_le_pow_left₀ (hx.trans_le ht.1).le ht.2 _)

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms integrable
#print axioms J_cont
#print axioms J_sub
#print axioms upper_gap
#print axioms lower_gap
