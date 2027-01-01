import BalanceWindow

/-! An ordinary prime with differential depth -1/2. At weight zero
    the first layer vanishes, and the middle layer contributes -4/15.
    Outside form one the flag fee covers every possible improvement
    in the outside bands. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Cost
variable {c w : ℝ}

theorem simple_bands_zero (hc : 0 ≤ c) : bands (G c) (H c (-1/2)) 0 = -(4/15) := by
  have h1 : G c 0 = 0 := by simp [G,min_eq_left hc]
  have h2 : H c (-1/2) 0 = -1/2 := by
    rw [H,min_eq_left (show -(1:ℝ)/2 ≤ 2*c-0 by linarith),min_eq_right (by norm_num)]
  simp only [bands,zero_div,h1,h2,integral_const,smul_eq_mul]
  ring

private theorem simple_outer {l u : ℝ} (c : ℝ) (hw : 0 ≤ w) (hl : 0 < l) (hlu : l ≤ u) :
    (∫ r in l..u, G c (w/r)) ≤ (u-l)*(w/l/2) := by
  have hi : IntervalIntegrable (fun r => G c (w/r)) MeasureTheory.volume l u :=
    ((g_continuous c).comp_continuousOn (continuousRatio w hl (hl.trans_le hlu))).intervalIntegrable
  have hm : (∫ r in l..u, G c (w/r)) ≤ ∫ _ in l..u, w/l/2 := by
    apply integral_mono_on hlu hi intervalIntegrable_const
    intro r hr
    exact (min_le_left ..).trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hw hl hr.1) (by norm_num))
  rwa [integral_const,smul_eq_mul] at hm

theorem simple_bands_le (c : ℝ) (hw : 0 ≤ w) :
    bands (G c) (H c (-1/2)) w ≤ -(4/15) + (7/24)*w := by
  have hc : Continuous (H c (-1/2)) := by unfold H; fun_prop
  have hi : IntervalIntegrable (fun r => H c (-1/2) (w/r)) MeasureTheory.volume (4/15) (4/5) :=
    (hc.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))).intervalIntegrable
  have hm : (∫ r in (4/15:ℝ)..4/5, H c (-1/2) (w/r)) ≤ ∫ _ in (4/15:ℝ)..4/5, -(1:ℝ)/2 := by
    apply integral_mono_on (by norm_num) hi intervalIntegrable_const
    intro r _
    exact (min_le_right ..).trans (min_le_left ..)
  rw [integral_const,smul_eq_mul] at hm
  unfold bands
  linarith only [hm,simple_outer (l:=1/5) (u:=4/15) c hw (by norm_num) (by norm_num),
    simple_outer (l:=4/5) (u:=1) c hw (by norm_num) (by norm_num)]

theorem simple_fee {f : Flag} (hf : f.form ≠ 1) : 1/3 ≤ flagHeight f := by
  have h2 : (2:ℝ) ≤ f.form := by
    have := f.form_pos
    exact_mod_cast (by omega : (2:ℤ) ≤ f.form)
  have hs : (2:ℝ)^2 ≤ (4/3)*(f.form:ℝ)^2 := by nlinarith
  have hl := log_le_log (by norm_num) hs
  rw [log_pow,Nat.cast_ofNat] at hl
  rw [flagHeight,f.height]
  linarith only [hl,Real.log_two_gt_d9]

end Cost
end
end Global366
#print axioms Global366.Cost.simple_bands_zero
#print axioms Global366.Cost.simple_bands_le
#print axioms Global366.Cost.simple_fee
