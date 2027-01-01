import SK1547End
import SK1552End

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


open Erdos366.DigitPrice Erdos366.RunFactors Module Real
open scoped BigOperators NumberField

omit [IsGalois ℚ E] in
theorem norm1558 (m : Multiplier E) :
    (Algebra.norm ℤ m.value).natAbs = Fintype.card (Residue m) := by
  rw [← Nat.card_eq_fintype_card]
  change _ = Ideal.absNorm (Ideal.span ({m.value} : Set (𝓞 E)))
  rw [Ideal.absNorm_span_singleton]

theorem product1558 {J : Type} [Fintype J] (m : J → Multiplier E)
    (hr : ∃ z : ℤ, z ≠ 0 ∧ ∏ j, ((m j).value : E) = (z:E)) (σ : E →+* ℂ) :
    (∏ j, ‖σ (m j).value‖) =
      exp ((∑ j, log (Fintype.card (Residue (m j)))) / (finrank ℚ E:ℝ)) := by
  have e : (0:ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  obtain ⟨z,_,hz⟩ := hr
  have hne (g : Gal(E/ℚ)) (j : J) (_ : j ∈ Finset.univ) :
      ‖σ (g ((m j).value : E))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr
      ((map_ne_zero_iff g g.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (m j).ne)))
  have eq (g : Gal(E/ℚ)) :
      (∑ j, log ‖σ (g ((m j).value : E))‖) = log (∏ j, ‖σ (m j).value‖) := by
    rw [← Real.log_prod (hne g),← norm_prod,← norm_prod,← map_prod σ,← map_prod g,
      ← map_prod σ,hz,map_intCast]
  have calc₀ : (finrank ℚ E:ℝ) * log (∏ j, ‖σ (m j).value‖) =
      ∑ j, log (Fintype.card (Residue (m j))) := by
    calc
      _ = ∑ g : Gal(E/ℚ), ∑ j, log ‖σ (g ((m j).value : E))‖ := by
        simp only [eq,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
          IsGalois.card_aut_eq_finrank,nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ =>
          (sum_center (norm1558 (m j)) σ).trans (mul_div_cancel₀ _ e.ne')
  rw [← calc₀,mul_div_cancel_left₀ _ e.ne',Real.exp_log]
  exact Finset.prod_pos fun j hj => lt_of_le_of_ne (norm_nonneg _) (hne 1 j hj).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.norm1558
#print axioms Erdos366.Skeleton.Neutral.product1558
