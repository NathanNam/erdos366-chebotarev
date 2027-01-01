import A6Upper

noncomputable section
open Finset Matrix
namespace Erdos366.A6.Bands
variable {ι : Type} [LinearOrder ι] [Fintype ι] (s : Bands ι)

/-- The positive row sum bounds the entire negative tail by the diagonal.
    A last row has no tail and contributes just its squared pivot. -/
theorem trace_cap : (s.Rᵀ * s.R).trace ≤ s.cap := by
  rw [Matrix.trace_mul_comm]
  unfold cap Matrix.trace
  refine sum_le_sum fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, ← sq]
  rw [← sum_erase_add univ (fun j => s.R i j ^ 2) (mem_univ i),
    s.R_diag, Real.sq_sqrt (s.F_pos i).le]
  split
  · have hn : ∀ j ∈ univ.erase i, 0 ≤ -s.R i j := by
      intro j hj
      rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
      · simp [s.R_zero h]
      · exact neg_nonneg.mpr (s.R_neg h).le
    have ht : ∑ j ∈ univ.erase i, -s.R i j ≤ Real.sqrt (s.F i) := by
      rw [sum_neg_distrib, sum_erase_eq_sub (mem_univ i), s.R_diag]
      linarith [s.R_sum_pos i]
    have hsq := (sum_sq_le_sq_sum_of_nonneg hn).trans
      ((sq_le_sq₀ (sum_nonneg hn) (Real.sqrt_nonneg _)).mpr ht)
    simp only [neg_sq, Real.sq_sqrt (s.F_pos i).le] at hsq
    linarith
  · rename_i hlast
    have hz : ∑ j ∈ univ.erase i, s.R i j ^ 2 = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have h : j < i := lt_of_le_of_ne
        (le_of_not_gt fun hij => hlast ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩⟩)
        (mem_erase.mp hj).1
      simp [s.R_zero h]
    rw [hz, zero_add]

#print axioms trace_cap

end Erdos366.A6.Bands
