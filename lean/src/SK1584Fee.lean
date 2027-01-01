import SK1543Sweep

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


open Finset Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open scoped BigOperators NumberField
set_option maxRecDepth 14500
omit [IsGalois ℚ E]
variable (p : Plan d G) (s u w : Fin p.A × Fin (Count d) → ℝ) (R : ℝ)

theorem twice1584 {e : ℝ} (he : e ≤ (batch G:ℝ) * p.out.mass * (G:ℝ)^(-2:ℝ) / 4)
    (hg : 0 < G) :
    let b := ∑ _ : Fin p.A × Alphabet d, e
    (∑ i : cells229 (XZ d p) (Fin (Count d)),
      p.out.mass * ((u i.1 - s i.1) * (w i.1 + R))) + (b+b) ≤
    ∑ i : cells229 (XZ d p) (Fin (Count d)),
      p.out.mass * ((u i.1 - s i.1) * (w i.1 + R) + 2) := by
  intro b
  have h₁ : (G:ℝ)^(-2:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hg) (by norm_num)
  have h₂ : e + e ≤ (batch G:ℝ) * (p.out.mass * 2) := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos (batch_pos G) p.out.mass_pos).le
    linarith only [he,h₃,mul_pos (batch_pos G) p.out.mass_pos]
  simp_rw [mul_add p.out.mass _ 2]
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  unfold b
  rw [← sum_add_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul,cells229,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  change (p.A:ℝ) * Count d * (e+e) ≤ (p.A:ℝ) * Count d * batch G * (p.out.mass*2)
  rw [mul_assoc _ (batch G:ℝ) _]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.twice1584
