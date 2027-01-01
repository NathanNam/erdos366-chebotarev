import SK187Level
import OAI.NumberTheory.Beal.Packet.Laws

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
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

omit [Nonempty X] in
/-- A rounding error may depend on every earlier coordinate. The cost
of adding a second variable is bounded without independence. -/
theorem addMoment213 (u z : X → ℂ) {s : ℝ}
    (hu : (𝔼 x, ‖u x‖^2) ≤ Real.exp s ^ 2)
    (hz : (𝔼 x, ‖z x‖^2) ≤ Real.exp s ^ 2) :
    (𝔼 x, ‖u x + z x‖^2) ≤ Real.exp (s + Real.log 2)^2 := by
  calc
    _ ≤ 𝔼 x, 2 * (‖u x‖^2 + ‖z x‖^2) := by
      refine expect_le_expect fun x _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖u x‖ - ‖z x‖)]
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
      linarith

/-- Ascend to the product assignment with the extra term. Each
marginal has exactly the original law. -/
theorem moment213 (u : X → ℂ) (z : Y → ℂ) {s : ℝ}
    (hu : (𝔼 x, ‖u x‖^2) ≤ Real.exp s ^ 2)
    (hz : (𝔼 y, ‖z y‖^2) ≤ Real.exp s ^ 2) :
    (𝔼 xy : X × Y, ‖u xy.1 + z xy.2‖^2) ≤ Real.exp (s + Real.log 2)^2 := by
  refine addMoment213 (fun xy : X × Y => u xy.1) (fun xy => z xy.2) ?_ ?_
  · rw [← univ_product_univ, expect_product]
    simpa only [Fintype.expect_const] using hu
  · rw [← univ_product_univ, expect_product]
    simpa only [Fintype.expect_const] using hz

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.addMoment213
#print axioms Erdos366.Skeleton.Neutral.moment213
