import SK203Mgf
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)



open Real Asymptotics

/-- Any fixed natural power of log is admissible for the endpoint width. -/
theorem polylog203 (k : ℕ) {R : ℕ → ℝ}
    (hr : R =O[atTop] (fun g => (Real.log g)^k)) :
    R =O[atTop] (fun g => (g:ℝ)^(1/4:ℝ)) := by
  apply hr.trans
  have hl := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show 0 < (1/4:ℝ) by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Real.rpow_natCast] using hl.isBigO

/-- The logarithmic clipping threshold can be paid even at quarter-power width. -/
theorem central203 {R : ℕ → ℝ} (H : ℝ)
    (hr : R =O[atTop] (fun g => (g:ℝ)^(1/4:ℝ))) :
    Tendsto (fun g : ℕ => R g * (150*H*Real.sqrt g*Real.log g) / (g:ℝ)) atTop (𝓝 0) := by
  have hs := (isBigO_refl (fun g : ℕ => Real.sqrt g) atTop).const_mul_left (150 * H)
  have hl : (fun g : ℕ => Real.log g) =o[atTop] (fun g => (g:ℝ)^(1/4:ℝ)) :=
    (isLittleO_log_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : (fun g : ℕ => R g * (150*H*Real.sqrt g*Real.log g)) =o[atTop]
      (fun g => (g:ℝ)) := by
    refine (hr.mul_isLittleO (hs.mul_isLittleO hl)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with g hg
    have h : 0 < (g:ℝ) := by exact_mod_cast hg
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h, ← Real.rpow_add h,
      show (1/4 + (1/2+1/4) : ℝ) = 1 by norm_num, Real.rpow_one]
  exact hc.tendsto_div_nhds_zero

/-- After division by G the discarded tails cost O(G^(-101/2)) even
when the absolute width grows like G^100. -/
theorem discard203 {R W : ℕ → ℝ} (H : ℝ)
    (hr : R =O[atTop] (fun g => (g:ℝ)^(1/4:ℝ)))
    (hw : W =O[atTop] (fun g => (g:ℝ)^100)) :
    Tendsto (fun g : ℕ =>
      (W g + R g)*(Real.exp 1*H*Real.sqrt g/(g:ℝ)^150) / (g:ℝ)) atTop (𝓝 0) := by
  have hr' : R =O[atTop] (fun g => (g:ℝ)^100) := by
    refine hr.trans (IsBigO.of_bound' ?_)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have h : 1 ≤ (g:ℝ) := by exact_mod_cast hg
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast _ 100]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  have ht := (isBigO_refl (fun g : ℕ => Real.sqrt g/(g:ℝ)^150 / (g:ℝ)) atTop).const_mul_left
    (Real.exp 1 * H)
  have hd : Tendsto (fun g : ℕ => (g:ℝ)^100 * (Real.sqrt g/(g:ℝ)^150 / (g:ℝ)))
      atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (show 0 < (101/2:ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with g hg
    have h : 0 < (g:ℝ) := by exact_mod_cast hg
    rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_sub_natCast h.ne',
      ← Real.rpow_sub_one h.ne', ← Real.rpow_natCast _ 100, ← Real.rpow_add h]
    norm_num
  simpa only [← mul_div_assoc] using ((hw.add hr').mul ht).trans_tendsto hd

theorem rate203 {e R W : ℕ → ℝ} {H : ℝ}
    (he : Tendsto (fun g => e g / (g:ℝ)) atTop (𝓝 0))
    (hr : R =O[atTop] (fun g => (g:ℝ)^(1/4:ℝ)))
    (hw : W =O[atTop] (fun g => (g:ℝ)^100)) :
    Tendsto (fun g : ℕ =>
      (2*e g + R g * (150*H*Real.sqrt g*Real.log g) +
        (W g + R g)*(Real.exp 1*H*Real.sqrt g/(g:ℝ)^150)) / (g:ℝ)) atTop (𝓝 0) := by
  simpa only [add_div, ← mul_div_assoc, mul_zero, zero_add] using
    (((he.const_mul 2).add (central203 H hr)).add (discard203 H hr hw))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.polylog203
#print axioms Erdos366.Skeleton.Neutral.central203
#print axioms Erdos366.Skeleton.Neutral.discard203
#print axioms Erdos366.Skeleton.Neutral.rate203
