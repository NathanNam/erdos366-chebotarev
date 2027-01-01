import SK203Rate
import SK203Words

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


open Asymptotics

/-- Normalize the sweep estimates by the fifth power before using
the one-dimensional rate. The resulting endpoint contribution is bounded. -/
theorem rate263 {e R W : ℕ → ℝ} {H : ℝ}
    (he : Tendsto (fun g => e g / (g:ℝ)^6) atTop (𝓝 0))
    (hr : R =O[atTop] (fun g => (g:ℝ)^5))
    (hw : W =O[atTop] (fun g => (g:ℝ)^100)) :
    Tendsto (fun g : ℕ => budget203 g H (W g) (R g) (e g) / (g:ℝ)^6) atTop (𝓝 0) := by
  have he' : Tendsto (fun g : ℕ => e g / (g:ℝ)^5 / g) atTop (𝓝 0) := by
    simpa only [div_div, ← pow_succ] using he
  have hr' : (fun g : ℕ => R g / (g:ℝ)^5) =O[atTop] (fun g => (g:ℝ)^(1/4:ℝ)) := by
    apply polylog203 0
    refine (hr.mul (isBigO_refl (fun g : ℕ => ((g:ℝ)^5)⁻¹) atTop)).congr' ?_ ?_
    · exact Eventually.of_forall fun g => (div_eq_mul_inv _ _).symm
    filter_upwards [eventually_gt_atTop (0:ℕ)] with g hg
    rw [mul_inv_cancel₀ (by positivity), pow_zero]
  have hw' : (fun g : ℕ => W g / (g:ℝ)^5) =O[atTop] (fun g => (g:ℝ)^100) := by
    refine IsBigO.trans (IsBigO.of_bound' ?_) hw
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
    rw [norm_div,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hg') 5)]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hg')
  refine (rate203 (H := H) he' hr' hw').congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with g hg
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  unfold budget203 radius203 error203
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rate263
