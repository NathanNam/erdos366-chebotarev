import SK172End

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

omit [IsGalois ℚ E] in
/-- The fixed tap coefficient and all floors obey the same eventual bound.
The index of a floor is chosen after the threshold. -/
theorem tapBudget89 {C : Type} [Fintype C] (U B : ℝ) (hU : 0 < U) (hB : 0 < B)
    (q : ∀ G : ℕ, Plan d G) :
    ∀ᶠ g : ℕ in atTop,
      (2 * Fintype.card C * (Module.finrank ℚ E : ℝ) * (B+3)) * (g:ℝ)^106 + 2 ≤ (g:ℝ)^110 ∧
      (∀ i, |(q g).floor i - (g:ℝ)^6| ≤ B * g → (q g).floor i + U ≤ 2*(g:ℝ)^6) := by
  let K : ℝ := 2 * Fintype.card C * (Module.finrank ℚ E : ℝ) * (B+3)
  have large (r : ℝ) : ∀ᶠ g : ℕ in atTop, r ≤ (g:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)
  filter_upwards [large 1, large (K+2), large (B+U)] with g hg hk hu
  have h0 : 0 < (g:ℝ) := (add_pos hB hU).trans_le hu
  constructor
  · have h106 : 1 ≤ (g:ℝ)^106 := one_le_pow₀ hg
    calc
      K * (g:ℝ)^106 + 2 ≤ (K+2) * (g:ℝ)^106 := by rw [add_mul]; linarith only [h106]
      _ ≤ (g:ℝ) * (g:ℝ)^106 := mul_le_mul_of_nonneg_right hk (pow_pos h0 _).le
      _ = (g:ℝ)^107 := (pow_succ' _ 106).symm
      _ ≤ (g:ℝ)^110 := pow_le_pow_right₀ hg (by decide : 107 ≤ 110)
  · intro i hi
    have hu' : U ≤ U * g := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hg hU.le
    have hsum : B*g + U*g ≤ (g:ℝ)^6 := by
      rw [← add_mul]
      exact (mul_le_mul_of_nonneg_right hu h0.le).trans (by
        rw [← sq]
        exact pow_le_pow_right₀ hg (by decide : 2 ≤ 6))
    linarith only [(abs_le.mp hi).2, hu', hsum]

omit [IsGalois ℚ E] in
/-- Both background scales are admissible at once, without a restriction
on the size of the prime in the first call. -/
theorem topBudget89 :
    ∀ᶠ g : ℕ in atTop,
      (∀ p : Nat.Primes, usedFraction g (reciprocalCap d * Real.log p.val / p.val) 0 ≤ 1) ∧
      usedFraction g (jetLoss d * (g:ℝ)^60) ((g:ℝ)^60) ≤ 1 := by
  have large (r : ℝ) : ∀ᶠ g : ℕ in atTop, r ≤ (g:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)
  filter_upwards [large 1, large (reciprocalCap d), large (jetLoss d)] with g hg hc hj
  have h0 : 0 < (g:ℝ) := zero_lt_one.trans_le hg
  constructor
  · intro p
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have hr : 0 < reciprocalCap d := div_pos (by positivity) d.mesh.positive
    have hu : reciprocalCap d * Real.log p.val / p.val ≤ reciprocalCap d :=
      (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (Real.log_le_self hp.le) hr.le)
    refine max_le ((div_le_one (pow_pos h0 300)).mpr (hu.trans (hc.trans ?_))) ?_
    · simpa only [pow_one] using pow_le_pow_right₀ hg (by decide : 1 ≤ 300)
    · rw [zero_div]; exact zero_le_one
  · refine max_le ((div_le_one (pow_pos h0 300)).mpr ?_)
      ((div_le_one (pow_pos h0 250)).mpr (pow_le_pow_right₀ hg (by decide : 60 ≤ 250)))
    calc
      jetLoss d * (g:ℝ)^60 ≤ (g:ℝ) * (g:ℝ)^60 :=
        mul_le_mul_of_nonneg_right hj (pow_pos h0 _).le
      _ = (g:ℝ)^61 := (pow_succ' _ 60).symm
      _ ≤ (g:ℝ)^300 := pow_le_pow_right₀ hg (by decide : 61 ≤ 300)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tapBudget89
#print axioms Erdos366.Skeleton.Neutral.topBudget89
