import BandArchUnit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

theorem direct_mono : AntitoneOn directEdge (Set.Ici 192) := by
  intro u hu v _ huv
  have h : (192:ℝ) ≤ u := hu
  have hp : 0 < u := by linarith
  have hb : 1/u ≤ (1:ℝ)/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ha := one_div_le_one_div_of_le hp huv
  have hc := (show (1:ℝ)/2 ≤ 1 by norm_num)
  have hi : 0 ≤ ∫ t in (1:ℝ)/2..1, ∫ r in (1/v)..(1/u), (t-r)⁻¹ := by
    refine intervalIntegral.integral_nonneg hc fun t ht =>
      intervalIntegral.integral_nonneg ha fun r hr => inv_nonneg.mpr ?_
    exact sub_nonneg.mpr (hr.2.trans (hb.trans ht.1))
  have he := cross_integral ha hb hc 1 1
  rw [near_cross ha hb hc] at he
  unfold directEdge diagonalEdge edge
  rw [min_eq_right (by linarith : (2:ℝ) ≤ u),min_eq_right (by linarith : (2:ℝ) ≤ v)]
  unfold rect at he
  linarith only [hi,he]

theorem far_mono : AntitoneOn negativeFar (Set.Ici 192) := by
  intro u hu v _ huv
  have h : (192:ℝ) ≤ u := hu
  have hp : 0 < u := by linarith
  have ha := one_div_le_one_div_of_le hp huv
  have hc := (show (1:ℝ)/2 ≤ 1 by norm_num)
  have hpv := one_div_pos.mpr (hp.trans_le huv)
  have hi : 0 ≤ ∫ t in (1:ℝ)/2..1, ∫ r in (1/v)..(1/u), (r+t)⁻¹ := by
    refine intervalIntegral.integral_nonneg hc fun t ht =>
      intervalIntegral.integral_nonneg ha fun r hr => inv_nonneg.mpr ?_
    exact add_nonneg (hpv.le.trans hr.1) ((show (0:ℝ) ≤ 1/2 by norm_num).trans ht.1)
  have he := reflection_integral hpv (hpv.trans_le ha) (by norm_num) hc 1 1
  unfold negativeFar edge farP
  unfold Spectral93.reflection at he
  linarith only [hi,he]

theorem Fbounds {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) : -1 ≤ F x ∧ F x ≤ 4 := by
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hi
  have hl := mul_le_mul_of_nonneg_left hi hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hx.le
  unfold F
  constructor
  · linarith
  · nlinarith

theorem direct_lower (u : ℝ) (h : 192 ≤ u) :
    -G (1/2) - 3 ≤ directEdge u := by
  have hp : 0 < 1/u := one_div_pos.mpr (by linarith)
  have he : 1/u < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h1 := Fbounds (x:=1/2 - 1/u) (by linarith) (by linarith)
  have h2 := Fbounds (x:=1 - 1/u) (by linarith) (by linarith)
  unfold directEdge diagonalEdge edge nearP
  rw [min_eq_right (by linarith : (2:ℝ) ≤ u), abs_sub_comm (1/u) (1/2),
    abs_sub_comm (1/u) 1, abs_of_nonneg (by linarith : 0 ≤ 1/2 - 1/u),
    abs_of_nonneg (by linarith : 0 ≤ 1 - 1/u)]
  linarith only [h1.1,h2.2]

theorem far_lower (u : ℝ) (h : 192 ≤ u) : -2 ≤ negativeFar u := by
  have hp : 0 < 1/u := one_div_pos.mpr (by linarith)
  have he : 1/u < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h1 := Fbounds (x:=1/u+1/2) (by linarith) (by linarith)
  have h2 := Fbounds (x:=1/u+1) (by linarith) (by linarith)
  unfold negativeFar edge farP
  linarith only [h1.2,h2.1]

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms direct_mono
#print axioms far_mono
#print axioms direct_lower
#print axioms far_lower
