import E59Slice

namespace Erdos366.Empirical
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {D X : Type} [Fintype D] [Fintype X] {k : ℕ}

/-- Regroup a word sum by the letter counts. -/
theorem hist_sum (w : Fin k → D) (b : D → ℝ) :
    (∑ i, b (w i)) = ∑ d, (hist w d).val * b d := by
  rw [← Finset.sum_fiberwise Finset.univ w (fun i => b (w i))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => b d)
    (fun i hi => congrArg b (Finset.mem_filter.mp hi).2), Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Normalize each squared entry so that the total in each letter fiber is at most one. -/
theorem normalize_fibers (f : X → D) (T : X → ℂ) (b : D → ℝ)
    (hb : ∀ d, (∑ x ∈ Finset.univ.filter (fun x => f x = d), ‖T x‖ ^ 2) ≤
      Real.exp (2 * b d)) :
    (∑ x, ‖T x‖ ^ 2 / Real.exp (2 * b (f x))) ≤ (Fintype.card D : ℝ) := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => ‖T x‖ ^ 2 / Real.exp (2 * b (f x)))]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_) (by simp)
  intro d _
  rw [Finset.sum_congr rfl (g := fun x => ‖T x‖ ^ 2 / Real.exp (2 * b d))
    (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), ← Finset.sum_div]
  exact (div_le_one (Real.exp_pos _)).mpr (hb d)

omit [Fintype X] in
/-- On the slice the normalization is constant. Outside, the entry is zero. -/
theorem normalize_slice (f : X → D) (h : D → Fin (k+1)) (T : X → ℂ) (b : D → ℝ)
    (x : Fin k → X) :
    ‖slice f k h T x‖ ^ 2 / Real.exp (2 * ∑ d, (h d).val * b d) ≤
      ∏ i, ‖T (x i)‖ ^ 2 / Real.exp (2 * b (f (x i))) := by
  by_cases hx : hist (f ∘ x) = h
  · subst h
    rw [← hist_sum, Finset.mul_sum, Real.exp_sum, Finset.prod_div_distrib,
      Finset.prod_pow, slice, ite_eq_left rfl, tpow_apply, norm_prod]
    exact le_rfl
  · rw [slice, ite_eq_right hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
    exact Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (Real.exp_pos _).le

end
end Erdos366.Empirical
