import SK1158Power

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


open Real Finset Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 3500000

theorem penalty1158 {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (k : ℕ) (C₀ : ℝ) :
    pen (m * exp (-2*(C₀ + 1/2))) b k =
      max 0 (k / b * (1/2 * log (k / b / m) + C₀)) := by
  by_cases h : k = 0
  · simp [h]
  have hk : 0 < (k:ℝ) := by positivity
  unfold pen
  rw [log_mul hb.ne' (by positivity),log_mul hm.ne' (exp_pos _).ne',log_exp,
      log_div (by positivity) hm.ne', log_div hk.ne' hb.ne']
  have he : (k:ℝ) / b * (1/2 * (log k - log b - log m) + C₀) =
      ((k:ℝ)/(2*b)) * (log k - (log b + (log m + -2*(C₀+1/2))) - 1) := by ring
  rw [he]
  rw [show ∀ u : ℝ, max 0 ((k:ℝ)/(2*b)*u) = (k:ℝ)/(2*b)*max 0 u from
    fun u => by rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]]
  ring

theorem allowance1158 {K : Type} [Field K] [NumberField K] {S : Type} [Fintype S]
    (κ b : ℝ) (hb : 0 < b) (m B : S → ℝ) :
    (∑ v : InfinitePlace K, (Place.inf v).weight *
      (κ/b * (∑ s, b * (m s / 2 * B s)))) = κ * ∑ s, m s / 2 * B s := by
  rw [← sum_mul,Place.sum_weight_inf,one_mul,← mul_sum,← mul_assoc,div_mul_cancel₀ _ hb.ne']

theorem exactCap1158 {K : Type} [Field K] [NumberField K] {S : Type} [Fintype S]
    (κ b : ℝ) (hb : 0 < b) (m : S → ℝ) :
    (∑ v : InfinitePlace K, (Place.inf v).weight *
      (κ/b * (∑ s, b * (m s / 2)))) = κ * ∑ s, m s / 2 := by
  simpa only [mul_one] using allowance1158 (K:=K) κ b hb m (fun _ => 1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.penalty1158
#print axioms Erdos366.Skeleton.Neutral.allowance1158
#print axioms Erdos366.Skeleton.Neutral.exactCap1158
