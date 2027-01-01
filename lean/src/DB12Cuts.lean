import DB12Pattern

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α σ : Type} [Fintype σ] {lo w : α → ℝ} {C : ℝ} {P : σ → List α}

/-- One ordered union for all symbols. Only the unbounded final
endpoint R will change with the period. -/
def cuts (lo w : α → ℝ) (P : σ → List α) : List ℝ :=
  (Finset.univ.biUnion fun s => (skips lo w 0 (P s)).toFinset).sort (· ≤ ·)

theorem mem_cuts (u : ℝ) : u ∈ cuts lo w P ↔ ∃ s, u ∈ skips lo w 0 (P s) := by
  simp [cuts,Finset.mem_sort,Finset.mem_biUnion]

theorem cuts_count (lo w : α → ℝ) (P : σ → List α) :
    (cuts lo w P).length ≤ ∑ s, (P s).length := by
  rw [cuts,Finset.length_sort]
  apply le_trans Finset.card_biUnion_le
  apply Finset.sum_le_sum
  intro s _
  exact (List.toFinset_card_le _).trans (skips_length lo w 0 (P s)).le

theorem cuts_order (ok : ∀ s, Pattern lo w C (P s)) :
    (0 :: cuts lo w P).Pairwise (· < ·) ∧ ∀ u ∈ cuts lo w P, u < C := by
  have h : ∀ u ∈ cuts lo w P, 0 < u ∧ u < C := by
    intro u hu
    obtain ⟨s,hs⟩ := (mem_cuts _).mp hu
    exact interior (ok s) u hs
  refine ⟨List.pairwise_cons.mpr ⟨fun u hu => (h u hu).1,?_⟩,fun u hu => (h u hu).2⟩
  exact Finset.sortedLT_sort _ |>.pairwise

/-- The cuts preserve all jumps, including repeated compressed positions.
The permutation in the tiling proof will count each pattern entry. -/
theorem covered (lo w : α → ℝ) (P : σ → List α) (s : σ) :
    ∀ v ∈ skips lo w 0 (P s), v ∈ 0 :: cuts lo w P :=
  fun _ hv => List.mem_cons_of_mem _ ((mem_cuts _).mpr ⟨s,hv⟩)

end
end Erdos366.CommonCuts
