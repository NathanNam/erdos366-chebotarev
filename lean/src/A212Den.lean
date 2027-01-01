import A212DenFloor

namespace Erdos366.Prices.Approx
open Filter Real
noncomputable section
set_option autoImplicit false

/-- Choose the auxiliary primes once, before choosing n. -/
theorem many_primes (S : Finset Nat.Primes) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ P : Finset Nat.Primes, Disjoint P S ∧ B < (P.card : ℝ) * a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (B / a)
  obtain ⟨P,hP,hc⟩ := S.finite_toSet.infinite_compl.exists_subset_card_eq k
  exact ⟨P, Finset.disjoint_left.mpr (fun _ hp => hP hp), by
    rw [hc]
    exact (div_lt_iff₀ ha).mp hk⟩

/-- A fixed linear surplus eventually absorbs both the floor loss and F. -/
theorem den_large {P : Finset Nat.Primes} {a B : ℝ} (ha : 0 < a)
    (hb : B < (P.card : ℝ) * a) (F : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ F ≤ log (primeProduct P (auxPower a n) : ℝ) - n * B := by
  let C := ∑ p ∈ P, log (p.val : ℝ)
  have hd := sub_pos.mpr hb
  obtain ⟨k,hk⟩ := exists_nat_gt ((F + C) / ((P.card : ℝ) * a - B))
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with n hnk hn
  have h := (div_lt_iff₀ hd).mp (hk.trans_le (Nat.cast_le.mpr hnk))
  have hg : (n : ℝ) * (P.card * a) - C ≤ log (primeProduct P (auxPower a n) : ℝ) :=
    (den_growth P ha n).1
  exact ⟨hn, by linarith only [h,hg]⟩

/-- Prices 2.12, the denominator construction. The field and the prescribed
precision enter only through the forbidden primes S and the real bounds B and F. -/
theorem denominators (S : Finset Nat.Primes) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (B F : ℝ) :
    ∃ P : Finset Nat.Primes, Disjoint P S ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ (∀ p : Nat.Primes, p.val ∣ m → p ∈ P) ∧
        F ≤ Real.log (m : ℝ) - n * B ∧
        (∀ p ∈ P, L / (n : ℝ) * Real.log (padicNorm p.val (1 / (m : ℚ)) : ℝ) ≤ δ / 2) := by
  have ha : 0 < δ / (2 * L) := div_pos hδ (mul_pos zero_lt_two hL)
  obtain ⟨P,hP,hb⟩ := many_primes S ha B
  refine ⟨P,hP,?_⟩
  filter_upwards [den_large ha hb F] with n hn
  exact ⟨primeProduct P (auxPower (δ / (2 * L)) n), primeProduct_pos _ _,
    primeProduct_support _ _, hn.2, den_aux P hδ hL hn.1⟩

end
end Erdos366.Prices.Approx
