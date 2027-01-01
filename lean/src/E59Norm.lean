import E59Fiber

namespace Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Frobenius bound on the histogram projection in Spectral 5.9. Summing the
normalized squared norms over all words gives the alphabet-size factor.
Each retained word has the same weight, even if some letters are absent. -/
theorem norm_slice {D X : Type} [Fintype D] [Fintype X] {k : ℕ}
    (f : X → D) (h : D → Fin (k+1)) (T : X → ℂ) (b : D → ℝ)
    (hb : ∀ d, (∑ x ∈ Finset.univ.filter (fun x => f x = d), ‖T x‖ ^ 2) ≤
      Real.exp (2 * b d)) :
    Real.sqrt (∑ x, ‖slice f k h T x‖ ^ 2) ≤
      Real.exp (k * (Real.log (Fintype.card D) / 2) + ∑ d, (h d).val * b d) := by
  let g (x : X) := ‖T x‖ ^ 2 / Real.exp (2 * b (f x))
  let B := ∑ d, (h d).val * b d
  have ha : (Fintype.card D : ℝ) ≤ Real.exp (Real.log (Fintype.card D)) := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card D)).eq_or_lt with he | hp
    · exact he.ge.trans (Real.exp_pos _).le
    exact (Real.exp_log hp).symm.le
  have hs : (∑ x, ‖slice f k h T x‖ ^ 2) / Real.exp (2 * B) ≤
      Real.exp (k * Real.log (Fintype.card D)) := by
    rw [Finset.sum_div]
    refine (Finset.sum_le_sum (fun x _ => normalize_slice f h T b x)).trans ?_
    change (∑ x : Fin k → X, ∏ i, g (x i)) ≤ _
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => X) (fun _ => g), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
    apply pow_le_pow_left₀ _ ((normalize_fibers f T b hb).trans ha)
    exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Real.exp_pos _).le
  refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
  refine ((div_le_iff₀ (Real.exp_pos _)).mp hs).trans_eq ?_
  rw [← Real.exp_add, sq, ← Real.exp_add]
  change Real.exp (_ + 2 * B) = Real.exp (_ + B + (_ + B))
  congr 1
  ring

end
end Erdos366.Empirical
