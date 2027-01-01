import SpliceMetric

/-! At the initial uniform list the entire symmetric block is active
or inactive. Reflection cancels the dependence on the label's length. -/
namespace Global366.SlotEnergy.Component.Splice
open GainLink Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem gs_total (n : ℕ) (L : ℝ) :
    (∑ i : Fin (n+1), gs n L i.val) = ∑ i : Fin (n+1), gs n 0 i.val := by
  rw [Fin.sum_univ_eq_sum_range (gs n L),Fin.sum_univ_eq_sum_range (gs n 0)]
  have hr : (∑ i ∈ range (n+1), gs n L (n-i)) = ∑ i ∈ range (n+1), gs n L i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (gs n L) (n+1)
  have h : (∑ i ∈ range (n+1), gs n L i) + (∑ i ∈ range (n+1), gs n L (n-i)) =
      2 * ∑ i ∈ range (n+1), gs n 0 i := by
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold gs
    rw [Nat.cast_sub hi',Nat.choose_symm hi']
    ring
  rw [hr] at h
  linarith only [h]

theorem gs_initial (n k b : ℕ) (L : ℝ) :
    (∑ i : Fin (n+1), if k ≤ b then gs n L i.val else 0) =
      ∑ i : Fin (n+1), if k ≤ b then gs n 0 i.val else 0 := by
  by_cases h : k ≤ b
  · simp only [h,ite_true]
    exact gs_total n L
  · simp [h]

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms gs_total
#print axioms gs_initial
