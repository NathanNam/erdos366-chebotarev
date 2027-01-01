import N57Grid
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {P : Type} [Fintype P] [DecidableEq P] {m : P → ℕ} {ζ : P → ℂ} {b : ℕ}

theorem alphabet_mean_power (hm : ∀ p, 4 ≤ m p)
    (hz : ∀ p, IsPrimitiveRoot (ζ p) (m p - 1)) {k : ℕ} (hk : k ≠ 0) (hlt : k ≤ 2) :
    mean (fun a => alphabet m ζ a ^ k) = (bias m : ℂ) := by
  rw [mean,alphabet_card hm,alphabet_power_sum hm hz hk hlt,mul_one,bias]
  push_cast
  rfl

omit [Fintype P] [DecidableEq P] in
theorem factor_lower_bound (hb : 2 ≤ b) (hm : ∀ p, b ^ 2 ≤ m p) (p : P) :
    4 ≤ m p :=
  (Nat.pow_le_pow_left hb 2).trans (hm p)

/-- The numerical symbol is the product of all component roots. -/
theorem alphabet_moments (hb : 2 ≤ b) (hm : ∀ p, b ^ 2 ≤ m p)
    (hz : ∀ p, IsPrimitiveRoot (ζ p) (m p - 1)) :
    Moments (alphabet m ζ) (bias m) := by
  have h := factor_lower_bound hb hm
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [alphabet, norm_prod]
    apply Finset.prod_eq_one
    intro p _
    have hp := h p
    exact grid_unit (by omega) (hz p) (a p)
  · simpa only [pow_one] using alphabet_mean_power h hz (k := 1) one_ne_zero (by decide)
  · simpa only [sq] using alphabet_mean_power h hz (k := 2) (by decide) le_rfl

omit [DecidableEq P] in
theorem bias_bounds [Nonempty P] (hb : 2 ≤ b) (hm : ∀ p, b ^ 2 ≤ m p) :
    0 ≤ bias m ∧ bias m ≤ 1 ∧ bias m ≤ 1 / (b : ℝ)^2 := by
  have hn : ∀ i ∈ Finset.univ, 1 ≤ m i := by
    intro i _
    exact le_trans (by decide : 1 ≤ 4) (factor_lower_bound hb hm i)
  obtain ⟨p⟩ := ‹Nonempty P›
  have hprod : (b : ℝ) ^ 2 ≤ ∏ p, (m p : ℝ) := by
    exact_mod_cast (hm p).trans (Finset.single_le_prod hn (Finset.mem_univ p))
  have h1 : (1 : ℝ) ≤ (b : ℝ)^2 := by
    exact_mod_cast (show 1 ≤ b ^ 2 from le_trans (by decide : 1 ≤ 4)
      (Nat.pow_le_pow_left hb 2))
  have hpos := lt_of_lt_of_le zero_lt_one h1
  unfold bias
  refine ⟨inv_nonneg.mpr (hpos.le.trans hprod), inv_le_one_of_one_le₀ (h1.trans hprod), ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le hpos hprod

/-- The moment identities hold unchanged after every field embedding. -/
theorem alphabet_embedded {K : Type} [Field K] {w : P → K} (σ : K →+* ℂ)
    (hb : 2 ≤ b) (hm : ∀ p, b ^ 2 ≤ m p)
    (hw : ∀ p, IsPrimitiveRoot (w p) (m p - 1)) :
    Moments (alphabet m (fun p => σ (w p))) (bias m) :=
  alphabet_moments hb hm (fun p => (hw p).map_of_injective σ.injective)

/-- Canonical primitive generators exist for all admissible sizes. -/
theorem alphabet_realized (hb : 2 ≤ b) (hm : ∀ p, b ^ 2 ≤ m p) :
    ∃ ζ : P → ℂ, (∀ p, IsPrimitiveRoot (ζ p) (m p - 1)) ∧
      Moments (alphabet m ζ) (bias m) := by
  let z := fun p => Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((m p - 1 : ℕ) : ℂ))
  have hz : ∀ p, IsPrimitiveRoot (z p) (m p - 1) := by
    intro p
    have hp := factor_lower_bound hb hm p
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  exact ⟨z,hz,alphabet_moments hb hm hz⟩

end
end Erdos366.Noise
