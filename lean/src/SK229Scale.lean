import SK228Taps
import SK203Clip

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


open scoped BigOperators

/-- Each letter contributes B equal summands. The constant error survives
normalization once, while the common width surcharge multiplies the mean depth change. -/
theorem scale229 {Z : Type} [Fintype Z] {B : ℕ} (hZ : 0 < Fintype.card Z)
    (hB : 0 < B) {μ : ℝ} (hμ : 0 < μ) (s t w : Z → ℝ) (R e : ℝ) :
    (∑ z : Z × Fin B, μ * ((t z.1 - s z.1) * (w z.1 + R) + e)) /
      (Fintype.card Z * (B : ℝ) * μ) =
      linear203 w 0 t - linear203 w 0 s + R * (𝔼 i, (t i - s i)) + e := by
  have h (i : Z) : (t i - s i) * (w i + R) + e =
      (t i * w i - s i * w i) + R * (t i - s i) + e := by ring
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, linear203, zero_add, Fintype.expect_eq_sum_div_card]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale229
