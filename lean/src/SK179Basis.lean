import SK175Selected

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open Finset Module
variable {K : Type} [Field K] {N : ℕ}

/-- One leading nonzero entry at each successive index gives a basis.
Evaluate a putative relation at that index and remove earlier coefficients. -/
theorem startBasis179 (v : Fin N → Fin N → K)
    (hf : ∀ i, Erdos366.Skeleton.Depths.first (v i) i) :
    ∃ b : Module.Basis (Fin N) K (Fin N → K), ∀ i, b i = v i := by
  have h : LinearIndependent K v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at he
      · exact (mul_eq_zero.mp he).resolve_right (hf i).1
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hj'|hj'
        · rw [ih j hj', zero_mul]
        · rw [(hf j).2 i hj', mul_zero]
  rcases isEmpty_or_nonempty (Fin N) with h₀ | h₁
  · exact ⟨Pi.basisFun K (Fin N), fun i => isEmptyElim i⟩
  · refine ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp), fun i => ?_⟩
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The reverse filtration sees every coordinate at or after the first
nonzero entry at the depth determined by that entry. -/
theorem availableReverse179 (H : ℝ) (h : Fin N → ℝ) (ha : StrictAnti h)
    (v : Fin N → K) (i : Fin N) (hf : Erdos366.Skeleton.Depths.first v i) :
    v ∈ Erdos366.Skeleton.Depths.reverse K H h (H - h i) := by
  have he : (∑ j, v j • Erdos366.Skeleton.Depths.row K j) = v := by
    funext a
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [Erdos366.Skeleton.Depths.row]
    · intro j _ hj
      simp [Erdos366.Skeleton.Depths.row, hj]
  rw [← he]
  apply Submodule.sum_mem
  intro j _
  rcases lt_or_ge j i with hj|hj
  · rw [hf.2 j hj, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j,rfl,sub_le_sub_left (ha.antitone hj) H⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.startBasis179
#print axioms Erdos366.Skeleton.Neutral.availableReverse179
