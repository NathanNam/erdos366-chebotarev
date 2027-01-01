import SK199Ultra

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



omit [IsGalois ℚ E] in
/-- A scalar pole of order b and poles of order a in the first column
give precisely the permissible exponent b+a*j in column j. This proof
uses no division and works even if the multiplier vanishes. -/
theorem ultraPole199 (v : FinPlace E) (p b a : ℕ) (i j : Fin (n+1))
    {u A B C D : v.place.Completion}
    (hu : ‖(p:v.place.Completion)^b * u‖ ≤ 1)
    (hA : ‖(p:v.place.Completion)^a * A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hC : ‖(p:v.place.Completion)^a * C‖ ≤ 1) (hD : ‖D‖ ≤ 1) :
    ‖(p:v.place.Completion)^(b+a*j.val) * (u * SymStep.entry n i.val j.val A B C D)‖ ≤ 1 := by
  have h := ultraCompletion199 v i j zero_le_one zero_le_one hA hB hC hD
  rw [one_pow, one_pow, one_mul, SymStep.entry_scale_col] at h
  rw [pow_add, pow_mul, mul_mul_mul_comm, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans h

omit [IsGalois ℚ E] in
/-- Outside the two exceptional sets, all five inputs are integral. -/
theorem ultraIntegral199 (v : FinPlace E) (i j : Fin (n+1))
    {u A B C D : E} (hu : v.abv u ≤ 1)
    (hA : v.abv A ≤ 1) (hB : v.abv B ≤ 1)
    (hC : v.abv C ≤ 1) (hD : v.abv D ≤ 1) :
    v.abv (u * SymStep.entry n i.val j.val A B C D) ≤ 1 := by
  have h := ultraAbv199 v i j zero_le_one zero_le_one hA hB hC hD
  rw [one_pow,one_pow,one_mul] at h
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.abv.nonneg _) hu).trans h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ultraPole199
#print axioms Erdos366.Skeleton.Neutral.ultraIntegral199
