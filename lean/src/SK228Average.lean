import SK228Taps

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
/-- A sum over the distinguished factor and a mean over all other
letters. This controls the error independently of the number of words. -/
theorem average228 {B C : Type} [Fintype B] [Fintype C] (f s : B → C → ℝ)
    (t ε : ℝ) (hB : 0 < Fintype.card B)
    (h : ∀ i j, |f i j - t * s i j| ≤ ε) :
    |(∑ i, ∑ j, f i j) / Fintype.card B - t *
      ((∑ i, ∑ j, s i j) / Fintype.card B)| ≤ Fintype.card C * ε := by
  have hb : 0 < (Fintype.card B:ℝ) := by exact_mod_cast hB
  simp only [← mul_div_assoc,← sub_div,Finset.mul_sum,← Finset.sum_sub_distrib,
    abs_div,abs_of_pos hb]
  apply (div_le_iff₀ hb).2
  calc
    _ ≤ ∑ i : B, ∑ _j : C, ε := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

/-- Convert the count of the selected letters from a sum into the
corresponding weight when the overall depth domain is a product. -/
theorem product228 {B C : Type} [Fintype B] [Fintype C] (w : B → C → ℝ) (t : ℝ) :
    linear203 (fun ij : B × C => (Fintype.card C:ℝ) * w ij.1 ij.2) 0 (fun _ => t) =
      linear203 (fun i => ∑ j, w i j) 0 (fun _ => t) := by
  rcases isEmpty_or_nonempty C with hC|hC
  · simp [linear203]
  have hc : (Fintype.card C:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [linear203,zero_add,Fintype.expect_eq_sum_div_card,Fintype.card_prod,
    Nat.cast_mul,Fintype.sum_prod_type,← Finset.mul_sum]
  rw [mul_left_comm, mul_comm (Fintype.card B:ℝ),mul_div_mul_left _ _ hc]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.average228
#print axioms Erdos366.Skeleton.Neutral.product228
