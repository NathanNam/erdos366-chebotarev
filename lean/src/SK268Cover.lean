import SK267Sharp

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


open WindowPrice
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000

theorem cover268 (l : L) (A : Finset (Fin (batch G) → 𝓞 E))
    (h : ∀ z, leafVector267 d p a c l z ∈ A) :
    Real.log (Set.range (leafVector267 d p a c l)).ncard / (batch G:ℝ) ≤
      Real.log A.card / (batch G:ℝ) := by
  have hr : Set.range (leafVector267 d p a c l) ⊆ (A : Set _) :=
    Set.range_subset_iff.mpr h
  have hs := Set.ncard_le_ncard hr A.finite_toSet
  rw [Set.ncard_coe_finset] at hs
  have hp := (Set.ncard_pos (Set.finite_range (leafVector267 d p a c l))).mpr
    (Set.range_nonempty _)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hs)) (batch_pos G).le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cover268
