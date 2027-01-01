import FitEnd

/-! A triangular change of the symmetric column has the same vanishing
tail when the diagonal is nonzero. On that slice only one term survives. -/
namespace Erdos366.GraphFit
open Global366.SlotEnergy Global366.SymStep Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {n : ℕ} {S : Type}

theorem triangular_diag (L : ℝ) (z : ℂ) (w : Coord n S → ℂ) (i : Fin (n+1))
    (h : ∀ j : Fin (n+1), i < j → w (.inl j) = 0) :
    symCol L 0 z (L:ℂ)⁻¹ w (.inl i) = (L:ℂ)^i.val * (L:ℂ)⁻¹^(n-i.val) * w (.inl i) := by
  simp only [symCol, Sum.elim_inl]
  rw [sum_eq_single_of_mem i (mem_univ i), entry_diag]
  intro j _ hj
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · rw [entry_triangular _ _ _ _ _ _ (show j.val < i.val from hlt), zero_mul]
  · rw [h j hgt, mul_zero]

theorem triangular_zero (L : ℝ) (z : ℂ) (w : Coord n S → ℂ) (i : Fin (n+1))
    (h : ∀ j : Fin (n+1), i < j → w (.inl j) = 0) :
    ∀ j : Fin (n+1), i < j → symCol L 0 z (L:ℂ)⁻¹ w (.inl j) = 0 := by
  intro j hj
  rw [triangular_diag L z w j (fun k hk => h k (lt_trans hj hk)), h j hj, mul_zero]

theorem triangular_eval (L : ℝ) (hL : 0 < L) (z : ℂ) (w : Coord n S → ℂ) (i : Fin (n+1))
    (h : ∀ j : Fin (n+1), i < j → symCol L 0 z (L:ℂ)⁻¹ w (.inl j) = 0) :
    symCol L 0 z (L:ℂ)⁻¹ w (.inl i) = (L:ℂ)^i.val * (L:ℂ)⁻¹^(n-i.val) * w (.inl i) := by
  classical
  apply triangular_diag
  intro j hj
  by_contra hne
  let s := univ.filter (fun k : Fin (n+1) => w (.inl k) ≠ 0)
  have hjs : j ∈ s := mem_filter.mpr ⟨mem_univ _,hne⟩
  have hn : s.Nonempty := ⟨j,hjs⟩
  let m := s.max' hn
  have hm : w (.inl m) ≠ 0 := (mem_filter.mp (s.max'_mem hn)).2
  have h0 := h m (lt_of_lt_of_le hj (le_max' s j hjs))
  have later (k : Fin (n+1)) (hk : m < k) : w (.inl k) = 0 := by
    by_contra hk0
    exact hk.not_ge (le_max' s k (mem_filter.mpr ⟨mem_univ _,hk0⟩))
  rw [triangular_diag L z w m later] at h0
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hL') (pow_ne_zero _ (inv_ne_zero hL'))) hm) h0

end Erdos366.GraphFit
#print axioms Erdos366.GraphFit.triangular_diag
#print axioms Erdos366.GraphFit.triangular_zero
#print axioms Erdos366.GraphFit.triangular_eval
