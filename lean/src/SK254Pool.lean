import SK252End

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

/-- The constant is chosen before the torus point. No phase or
individual sample maximum occurs in it. -/
def limit254 {X : Type} [Fintype X] (B : ℕ) (f : X → ℝ) : ℝ :=
  (B:ℝ) * (𝔼 x, f x) + 2*(1+Real.log (Nat.card X))

theorem pool254 {X Λ : Type} [Fintype X] [Fintype Λ] (B : ℕ) (f : X → ℝ)
    (g : Λ → X → ℝ) (Q : X → Λ → ℝ)
    (hm : (𝔼 e, 𝔼 x, g e x) ≤
      (B:ℝ)/2 * (𝔼 x, 𝔼 e, Q x e) + 2*(1+Real.log (Nat.card X)))
    (hf : ∀ x, (𝔼 e, Q x e)/2 < f x) :
    (𝔼 e, 𝔼 x, g e x) ≤ limit254 B f := by
  refine hm.trans (add_le_add_left ?_ _)
  rw [div_mul_eq_mul_div,mul_div_assoc,expect_div]
  exact mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => (hf x).le) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.limit254
#print axioms Erdos366.Skeleton.Neutral.pool254
