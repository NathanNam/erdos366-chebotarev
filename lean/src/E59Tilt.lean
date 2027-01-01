import E59Count

namespace Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- A single tilted letter gives a lower bound on the per-copy logarithmic
deficit, even for a proper nonempty subset of the histogram class. -/
theorem tilt {A : Type} [Fintype A] [Nonempty A] {k : ℕ} (hk : 0 < k)
    {words : Finset (Fin k → A)} (hw : words.Nonempty) {h : A → Fin (k+1)}
    (hh : ∀ w ∈ words, hist w = h) (x : A) {b : ℝ} (hb : |b| ≤ 1/2) :
    (h x).val / (k : ℝ) * Real.log (1+b) - Real.log (1 + (Fintype.card A : ℝ)⁻¹*b) ≤
      Real.log (Fintype.card A) - Real.log words.card / k := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hw' : 0 < (words.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hw)
  have hb' : 0 < 1+b := by linarith only [(abs_le.mp hb).1]
  have ha : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (Fintype.card A : ℝ) := zero_lt_one.trans_le ha
  have he : (Fintype.card A : ℝ) + b =
      (Fintype.card A : ℝ) * (1 + (Fintype.card A : ℝ)⁻¹*b) := by
    rw [mul_add, mul_one, mul_inv_cancel_left₀ hp.ne']
  have hq : 0 < 1 + (Fintype.card A : ℝ)⁻¹*b := by
    apply pos_of_mul_pos_right _ hp.le
    rw [← he]
    linarith only [ha, hb']
  have hc := Real.log_le_log (mul_pos hw' (pow_pos hb' _)) (weighted_count hh x hb'.le)
  rw [Real.log_mul hw'.ne' (pow_pos hb' _).ne', Real.log_pow, Real.log_pow,
    he, Real.log_mul hp.ne' hq.ne'] at hc
  apply le_of_mul_le_mul_left _ hk'
  rw [mul_sub, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hk'.ne', mul_div_cancel₀ _ hk'.ne']
  linarith only [hc]

end
end Erdos366.Empirical
