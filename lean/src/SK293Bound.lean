import SK293Geom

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


open Finset
open scoped BigOperators
local notation "size[" n "]" => 2*((n:ℕ)+1)
variable {ω : ℂ} {n : ℕ}
set_option maxHeartbeats 7800000

theorem bound293 (r z B : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖(r*z^2)^n*(z^2*B) / (1-(r*z^2)^(n+1))‖ ≤ ‖r‖^n * ‖B‖ / (1-‖r‖) := by
  have h₂ : ‖z^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have ha : ‖r*z^2‖ ≤ ‖r‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h₂
  have hb : ‖(r*z^2)^(n+1)‖ ≤ ‖r‖ := by
    rw [norm_pow,pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ha.trans hr.le))).trans ha
  have hd : 1-‖r‖ ≤ ‖1-(r*z^2)^(n+1)‖ := by
    calc
      _ ≤ ‖(1:ℂ)‖ - ‖(r*z^2)^(n+1)‖ := by rw [norm_one]; gcongr
      _ ≤ _ := norm_sub_norm_le _ _
  rw [norm_div,norm_mul,norm_pow,norm_mul (z^2) B]
  have hn : ‖r*z^2‖^n * (‖z^2‖*‖B‖) ≤ ‖r‖^n * ‖B‖ :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha n)
      (mul_le_of_le_one_left (norm_nonneg _) h₂) (by positivity) (by positivity)
  exact (div_le_div_of_nonneg_right hn (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hr) hd)

theorem small293 (r : ℂ) (hr : ‖r‖ < 1) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z B : ℂ, ‖z‖ ≤ 1 → ‖B‖ ≤ M →
      ‖(r*z^2)^n*(z^2*B) / (1-(r*z^2)^(n+1))‖ < ε := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr).mul_const M).div_const (1-‖r‖)
  rw [zero_mul,zero_div] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro z B hz hB
  refine lt_of_le_of_lt ((bound293 r z B hr hz n).trans ?_) hn
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (by positivity)) (sub_nonneg.mpr hr.le)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bound293
#print axioms Erdos366.Skeleton.Neutral.small293
