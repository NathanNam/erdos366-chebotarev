import PulsePNTConsequence
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT


def oscillation (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ico (1:ℝ) x, (f t - 1/2) * remainder t

theorem mean_integrable {x : ℝ} (hx : 1 ≤ x) :
    IntegrableOn (fun t => remainder t / 2) (Ico (1:ℝ) x) := by
  have hx' := zero_lt_one.trans_le hx
  have hd := integrable zero_lt_one hx'
  have hh := integrable (a := 1/2) (b := x/2) (by norm_num) (by positivity)
  have hi : IntervalIntegrable (fun t => discrepancy (t/2)) volume 1 x := by
    have hi' := hh.comp_mul_right (c := (2:ℝ)⁻¹)
    simpa [div_eq_mul_inv,mul_assoc] using hi'
  have hn : IntervalIntegrable (fun t => -discrepancy t) volume 1 x := hd.neg
  simp only [remainder_eq]
  exact (intervalIntegrable_iff_integrableOn_Ico_of_le hx).mp
    ((hn.div_const _).add (hi.div_const _))

theorem integral_split {x : ℝ} (hx : 1 ≤ x) (f : ℝ → ℝ)
    (hB : IntegrableOn (fun v => f v / v) (Ico (1:ℝ) x))
    (hC : IntegrableOn (fun v => (ψ v - ψ (v/2)) * (f v / v^2)) (Ico (1:ℝ) x)) :
    (∫ t in Ico (1:ℝ) x, f t / t) / 2 -
      (∫ v in Ico (1:ℝ) x, (ψ v - ψ (v/2)) * (f v / v^2)) =
        oscillation f x + constantPart x := by
  let s := Ico (1:ℝ) x
  have hi := hB.div_const 2
  have hm := mean_integrable hx
  have he : oscillation f x =
      ∫ t in s, ((f t / t) / 2 - (ψ t - ψ (t/2)) * (f t / t^2)) - remainder t / 2 := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    have hp : 0 < t := zero_lt_one.trans_le ht.1
    unfold remainder
    field_simp
    ring
  have hk : IntegrableOn (fun t => ((f t / t) / 2 - (ψ t - ψ (t/2)) * (f t / t^2))) (Ico (1:ℝ) x) :=
    hi.sub hC
  unfold s at he
  rw [he,constantPart,intervalIntegral.integral_of_le hx,← integral_Ico_eq_integral_Ioc,
      integral_sub hk hm,integral_sub hi hC,integral_div,sub_add_cancel]

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms oscillation
#print axioms mean_integrable
#print axioms integral_split
