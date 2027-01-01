import BandScalar
open Filter MeasureTheory Chebyshev Finset
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Global366.PulsePNT

theorem J_half : J (1/2) = Real.log 2 := by
  unfold J
  rw [intervalIntegral.integral_symm]
  have he : (∫ t in (1/2:ℝ)..1, discrepancy t) = ∫ t in (1/2:ℝ)..1, -t⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
    have hp : 0 < t := by linarith [ht.1]
    rw [discrepancy,psi_eq_zero_of_le_one ht.2]
    field_simp
    ring
  rw [he,intervalIntegral.integral_neg,integral_inv_of_pos (by norm_num) zero_lt_one,neg_neg]
  norm_num

def universalMean : ℝ := (1 + Real.eulerMascheroniConstant - Real.log 2)/4

theorem scalar_mean_iff :
    ScalarInput ↔ Tendsto constantPart atTop (𝓝 universalMean) := by
  rw [ScalarInput,harmonic_iff,constantPart_iff,J_half]
  unfold universalMean
  ring_nf

theorem mean_implies_pnt (h : ∃ L : ℝ, Tendsto constantPart atTop (𝓝 L)) : PNT :=
  h.elim fun _ hl => pnt_of_mean hl

theorem scalar_implies_pnt (h : ScalarInput) : PNT :=
  pnt_of_harmonic h

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms J_half
#print axioms scalar_mean_iff
#print axioms mean_implies_pnt
#print axioms scalar_implies_pnt
