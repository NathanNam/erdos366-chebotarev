import SK262End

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

omit [IsGalois ℚ E] in
/-- An identity output column selects its own component before the
row mixing. The row's absolute coefficient sum controls every assignment,
so the same squared bound holds after taking its mean. -/
theorem mix264 {C : Type} [Fintype C] (p : Plan d G) (j : C → Alphabet d)
    (U B : ℝ)
    (hv : ∀ a c b z (φ : E →+* ℂ), ‖φ ((p.pkt a (j c)).value b z)‖ ≤ Real.exp U)
    (hmix : ∀ a (φ : E →+* ℂ), (∑ b, ‖φ (p.mix a b)‖) ≤ Real.exp B)
    (i : cells229 (restrictTo d p j) C) (φ : E →+* ℂ) :
    (𝔼 x, ‖φ (signal (restrictTo d p j) i.1.1 i.2
      ((1 : Matrix C C (𝓞 E)) i.1.2) x)‖^2) ≤ Real.exp (U+B)^2 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [signalUnit (restrictTo d p j) i.1.1 i.2 i.1.2 _ (fun _ => Matrix.one_apply)]
  simp only [component,map_sum,map_mul]
  refine (norm_sum_le ..).trans ?_
  rw [Real.exp_add,mul_comm (Real.exp U)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hmix i.1.1 φ) (Real.exp_pos U).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hv a i.1.2 i.2 (z (a,i.1.2)) φ) (norm_nonneg _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mix264
