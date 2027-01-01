import SK257End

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

/-- Split the explicit majorant after joint estimation. The same X is
used throughout, so no independence of samples is required. -/
theorem pool280 {X Λ I : Type} [Fintype X] [Fintype Λ] [Fintype I]
    (B : ℕ) (f : I → X → ℝ) (g : Λ → X → ℝ) (Q : X → I → ℝ)
    (hm : (𝔼 e, 𝔼 x, g e x) ≤ (B:ℝ)/2 * (𝔼 x, ∑ k, Q x k) +
      (Fintype.card (Fin 2 × I) : ℝ)*(1+Real.log (Nat.card X)))
    (hf : ∀ x k, Q x k/2 < f k x) :
    (𝔼 e, 𝔼 x, g e x) ≤ ∑ k, limit254 B (f k) := by
  apply hm.trans
  have hc : (Fintype.card (Fin 2 × I):ℝ) * (1+Real.log (Nat.card X)) =
      ∑ _k : I, 2 * (1+Real.log (Nat.card X)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
      sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [expect_sum_comm,mul_sum,hc,← sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => add_le_add_left ?_ _
  rw [div_mul_eq_mul_div,mul_div_assoc,expect_div]
  exact mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => (hf x k).le) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pool280
