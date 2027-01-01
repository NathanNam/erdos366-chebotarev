import SK202Emit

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


open WindowPrice Profile Spectral NeutralSubstitution
variable {I : Type} [Fintype I]

omit [IsGalois ℚ E] in
/-- Write the cleared sheet reading as one integral residual and one
pole sum. The factors clearing the individual poles may be different. -/
theorem combine211 (Q : Sheet201 E I) (i : I) (e c M : I → E) (B : I → I → E)
    (he : ∀ j, Q.χ i j = e j + ∑ k, c k * B k j)
    (X Y : I → 𝓞 E)
    (hy : ∀ k, c k ≠ 0 → M k ≠ 0 ∧ (Y k : E) = M k * ∑ j, B k j * (X j : E)) :
    ((∑ j, Q.num i j * X j : 𝓞 E) : E) =
      (Q.den i : E) * ((∑ j, e j * X j) + ∑ k, c k / M k * Y k) := by
  have hp : (∑ k, c k / M k * Y k) = ∑ j, (∑ k, c k * B k j) * (X j : E) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I))
      (f := fun j k => c k * B k j * (X j : E))]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : c k = 0
    · simp [h]
    obtain ⟨hm,hy'⟩ := hy k h
    rw [hy',← mul_assoc,div_mul_cancel₀ _ hm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm
  push_cast
  rw [hp,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul,← he,← mul_assoc]
  exact congrArg (· * (X j : E)) (Q.eqn i j)

omit [IsGalois ℚ E] in
theorem logPole211 {v : FinPlace E} {κ t r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (q : ℕ) (x M : E) (hm : v.abv M = 1)
    (hx : v.abv x ≤ (v.resPrime.val:ℝ)^q) (hn : x / M ≠ 0) :
    t * r + κ * Real.log (v.abv (x / M)) ≤
      max 0 (t + κ * q * Real.log v.resPrime.val / r) * r := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le)
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  have hl := Real.log_le_log (v.abv.pos hn)
    (show v.abv (x/M) ≤ (v.resPrime.val:ℝ)^q by rw [map_div₀,hm,div_one]; exact hx)
  rw [Real.log_pow] at hl
  rw [mul_assoc κ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hκ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.combine211
#print axioms Erdos366.Skeleton.Neutral.logPole211
