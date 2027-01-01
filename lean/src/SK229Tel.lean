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
variable {Z : Type} [Fintype Z] (ord : Z ≃ Fin (Fintype.card Z)) (s t : Z → ℝ)

def state229 (k : ℕ) (i : Z) : ℝ := if (ord i).val < k then t i else s i

theorem first229 : state229 ord s t 0 = s := by
  funext i
  simp [state229]

theorem last229 : state229 ord s t (Fintype.card Z) = t := by
  funext i
  simp only [state229,ite_eq_left (ord i).isLt]

theorem change229 (i : Z) :
    state229 ord s t ((ord i).val+1) = Function.update
      (state229 ord s t (ord i).val) i (t i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [state229]
  rw [Function.update_of_ne h]
  have hne : (ord j).val ≠ (ord i).val := fun he => h (ord.injective (Fin.ext he))
  simp only [state229,Nat.lt_succ_iff,le_iff_lt_or_eq,hne,or_false]

/-- Earlier positions can be used as advice up through the new depth. -/
theorem ready229 (ha : Antitone (t ∘ ord.symm)) (i j : Z) (h : ord j < ord i) :
    t i ≤ state229 ord s t (ord i).val j := by
  rw [state229,ite_eq_left (show (ord j).val < (ord i).val from h)]
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using ha h.le

theorem telescope229 (F : (Z → ℝ) → ℝ) (b : Z → ℝ)
    (h : ∀ i, let x := state229 ord s t (ord i).val
              F (Function.update x i (t i)) - F x ≤ b i) :
    F t - F s ≤ ∑ i, b i := by
  let g := fun k => F (state229 ord s t k)
  calc
    _ = g (Fintype.card Z) - g 0 := by rw [show g (Fintype.card Z) = F t from congrArg F (last229 ord s t),
      show g 0 = F s from congrArg F (first229 ord s t)]
    _ = ∑ i : Fin (Fintype.card Z), (g (i.val+1) - g i.val) := by
      rw [← Finset.sum_range_sub g,← Fin.sum_univ_eq_sum_range]
    _ ≤ _ := by
      rw [← Equiv.sum_comp ord]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold g
      rw [change229]
      exact h i


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.state229
#print axioms Erdos366.Skeleton.Neutral.first229
#print axioms Erdos366.Skeleton.Neutral.last229
#print axioms Erdos366.Skeleton.Neutral.change229
#print axioms Erdos366.Skeleton.Neutral.ready229
#print axioms Erdos366.Skeleton.Neutral.telescope229
