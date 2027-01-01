import SK1495Rate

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


open scoped NumberField
theorem transfer1630 {u v x y a b t p : ℝ} (h : t * u - a ≤ x)
    (hw : u = v) (he : x + p ≤ y + p + b) : t * v - (a+b) ≤ y := by
  rw [← hw]
  linarith

theorem error1630 (g : ℝ) (n : ℕ) (hg : 2 ≤ g) (hn : (n:ℝ) + 1 ≤ g) :
    g^(-1:ℝ) + g^(-2:ℝ)/4 + ((n:ℝ) + 1) * (9/(2*g)) ≤ 6 := by
  have hg' : 1 ≤ g := by linarith
  have h₁ : g^(-1:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hg' (by norm_num)
  have h₂ : g^(-2:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hg' (by norm_num)
  have h₃ : ((n:ℝ) + 1) * (9/(2*g)) ≤ 9/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 2*g)]
    linarith only [hn]
  linarith only [h₁,h₂,h₃]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transfer1630
#print axioms Erdos366.Skeleton.Neutral.error1630
