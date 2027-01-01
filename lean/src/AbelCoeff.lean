import AbelMeanDef
import AbelAverages

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem coeff_diff (χ : DirichletCharacter ℂ M) (f g : ℕ → ℝ) :
    coeff χ f - coeff χ g = coeff χ (fun b => f b - g b) := by
  simp only [coeff,Complex.ofReal_sub,mul_sub,sum_sub_distrib,sub_div]

theorem coeff_mean (hm : M.Prime) (χ : DirichletCharacter ℂ M)
    (f : ℕ → ℝ → ℝ) (K : ℝ) (h : ∀ b ∈ Ico 1 M, LogMean (f b) K) :
    MeansTo (fun t => coeff χ (fun b => f b t)) (coeff χ (fun _ => K)) := by
  let a := fun b t => f b t - K
  have hi (x : ℝ) (hx : 1 ≤ x) (b : ℕ) (hb : b ∈ Ico 1 M) :
      IntegrableOn (fun t => χ (b : ZMod M) * (a b t : ℂ)) (Set.Ioc 1 x) := by
    have hi' : IntervalIntegrable (a b) volume 1 x :=
      ((h b hb).int x hx).sub intervalIntegrable_const
    exact hi'.1.integrable.ofReal.const_mul _
  constructor
  · intro x hx
    simp_rw [coeff_diff]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact (integrable_finsetSum _ (hi x hx)).div_const _
  · choose! C hc hC using fun b hb => (h b hb).bound
    refine ⟨∑ b ∈ Ico 1 M, C b,sum_nonneg hc,?_⟩
    intro x hx
    have he : (∫ t in (1:ℝ)..x,
        coeff χ (fun b => f b t) - coeff χ (fun _ => K)) =
          coeff χ (fun b => ∫ t in (1:ℝ)..x, a b t) := by
      simp_rw [coeff_diff]
      change (∫ t in (1:ℝ)..x, (∑ b ∈ Ico 1 M, χ (b : ZMod M) * (a b t:ℂ)) /
        ((M:ℂ)-1)) = _
      simp_rw [intervalIntegral.integral_of_le hx]
      rw [integral_div,integral_finsetSum _ (hi x hx)]
      simp only [coeff,integral_const_mul,integral_complex_ofReal]
    rw [he]
    apply coeff_bound hm
    intro b hb
    exact (hC b hb x hx).trans (mul_le_mul_of_nonneg_right
      (single_le_sum hc hb) (by linarith [Real.log_nonneg hx]))

theorem err_mean : ∃ K : ℝ, ∀ {M : ℕ}, M.Prime → 2 < M →
    ∀ (χ : DirichletCharacter ℂ M) (d : Pulse M),
      MeansTo (errFunction χ d) (coeff χ (fun _ => K)) := by
  obtain ⟨K,hK⟩ := response_mean
  exact ⟨K,fun hm hl χ d => coeff_mean hm χ (remainder d) K (hK hm hl d)⟩

theorem pul_mean (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M) (d : Pulse M) :
    MeansTo (pulFunction χ d) (pulMean χ) := by
  apply coeff_mean hm χ (fun b t => tableSample (fullPulse d) t b) (1/2)
  intro b _
  have h : LogMean (fun t => labelOsc d b t + 1/2) (0+1/2) := by
    apply LogMean.const_add (a:=0)
    refine ⟨fun x _ => labelOsc_interval hl d b 1 x, pulseDeviation d,
      pulseDeviation_nonneg hl d,fun x hx => ?_⟩
    simp only [sub_zero]
    exact (labelOsc_bound hl d b 1 x).trans
      (le_mul_of_one_le_right (pulseDeviation_nonneg hl d)
        (le_add_of_nonneg_right (Real.log_nonneg hx)))
  rw [zero_add] at h
  exact h.congr (fun t ht => by rw [labelOsc_eq d b ht,sub_add_cancel])

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms coeff_diff
#print axioms coeff_mean
#print axioms err_mean
#print axioms pul_mean
