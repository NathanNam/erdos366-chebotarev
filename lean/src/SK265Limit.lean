import SK263End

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

/-- The common shift error tends uniformly to zero over bounded nonnegative
increments, for the explicit bounds on width, sweep rate and endpoint error. -/
theorem limit265 (H K N J T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ θ : ℝ, 0 ≤ θ → θ ≤ T →
      8*θ*(3*budget203 g H (K*N*(3*(g:ℝ)^100)) (K*(N*((J+11)*(g:ℝ)^5)))
        (K*(g:ℝ)^5))/(g:ℝ)^6 ≤ ε := by
  let B := fun g : ℕ => budget203 g H (K*N*(3*(g:ℝ)^100))
    (K*(N*((J+11)*(g:ℝ)^5))) (K*(g:ℝ)^5)
  have h₀ : Tendsto (fun g : ℕ => K*(g:ℝ)^5/(g:ℝ)^6) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := K)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with g hg
    have hp : 0 < (g:ℝ) := by exact_mod_cast hg
    field_simp
  have h : Tendsto (fun g : ℕ => B g/(g:ℝ)^6) atTop (𝓝 0) :=
    rate263 (H := H) (e := fun g => K*(g:ℝ)^5) h₀
      ((((isBigO_refl (fun g : ℕ => (g:ℝ)^5) atTop).const_mul_left
        (J+11)).const_mul_left N).const_mul_left K)
      (((isBigO_refl (fun g : ℕ => (g:ℝ)^100) atTop).const_mul_left 3).const_mul_left (K*N))
  have h' := h.abs.const_mul (24*T)
  rw [abs_zero,mul_zero] at h'
  filter_upwards [h'.eventually (gt_mem_nhds he)] with g hg
  intro θ hθ hθT
  calc
    _ = 24*θ*(B g/(g:ℝ)^6) := by unfold B; ring
    _ ≤ 24*θ*|B g/(g:ℝ)^6| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ 24*T*|B g/(g:ℝ)^6| := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hθT (by norm_num)) (abs_nonneg _)
    _ ≤ ε := hg.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.limit265
