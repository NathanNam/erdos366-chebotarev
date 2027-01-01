import DilStrip
import DilRational
import DilRect

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Complex (I)
open scoped Real

theorem vertical_remainder {H : ℂ → ℂ} {c b : ℝ} (hb : b ≠ 1)
    (hc : deriv H 1 = (c:ℂ)) {f : ℝ → ℂ} (hi : Integrable f)
    (he : ∀ᵐ t : ℝ, H ((b:ℂ)+(t:ℂ)*I) / ((b:ℂ)+(t:ℂ)*I-1)^2 = f t) :
    Tendsto (fun T : ℝ => (∫ t in -T..T, remainderWave H ((b:ℂ)+(t:ℂ)*I)).re)
      atTop (𝓝 ((∫ t, f t).re - (if 1 < b then π*c else -(π*c)))) := by
  have h := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  apply ((Complex.continuous_re.continuousAt.tendsto.comp h).sub
    (pole_vertical (H 1) c b hb)).congr'
  filter_upwards with T
  change (∫ t in -T..T, f t).re - _ = _
  rw [← Complex.sub_re,← intervalIntegral.integral_sub
    (hi.intervalIntegrable) (pole_interval (H 1) c b hb T)]
  apply congrArg Complex.re
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he] with t ht
  intro _
  have hn : (b:ℂ)+(t:ℂ)*I ≠ 1 := by
    intro h'
    exact hb (by simpa using congrArg Complex.re h')
  rw [remainder_formula H hn,hc,ht]

theorem compare_vertical {H : ℂ → ℂ} {c : ℝ} (hd : DifferentiableOn ℂ H strip)
    (ht : Tendsto (edgeWave (remainderWave H)) atTop (𝓝 0))
    (hb : Tendsto (edgeWave (remainderWave H)) atBot (𝓝 0))
    (hc : deriv H 1 = (c:ℂ)) {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hr : ∀ᵐ t : ℝ, H ((↑(9/8:ℝ):ℂ)+(t:ℂ)*I) / ((↑(9/8:ℝ):ℂ)+(t:ℂ)*I-1)^2 = f t)
    (hl : ∀ᵐ t : ℝ, H ((↑(1/2:ℝ):ℂ)+(t:ℂ)*I) / ((↑(1/2:ℝ):ℂ)+(t:ℂ)*I-1)^2 = g t) :
    ((∫ t, f t)/((2*π:ℝ):ℂ)).re - ((∫ t, g t)/((2*π:ℝ):ℂ)).re = c := by
  have h := rect_shift (by norm_num : (1:ℝ)/2 ≤ 9/8) (remainder_diff hd) ht hb
  have h₁ := vertical_remainder (b:=9/8) (by norm_num) hc hf hr
  have h₂ := vertical_remainder (b:=1/2) (by norm_num) hc hg hl
  have ha := Complex.continuous_re.continuousAt.tendsto.comp h
  simp only [Function.comp_def,Complex.sub_re,Complex.zero_re] at ha
  have he := tendsto_nhds_unique (h₁.sub h₂) ha
  rw [ite_eq_left (by norm_num : (1:ℝ)<9/8),ite_eq_right (by norm_num : ¬(1:ℝ)<1/2)] at he
  rw [Complex.div_ofReal_re,Complex.div_ofReal_re,← sub_div]
  apply (div_eq_iff (by positivity : (2*π:ℝ) ≠ 0)).mpr
  linarith

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms vertical_remainder
#print axioms compare_vertical
