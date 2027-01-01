import OAI.NumberTheory.Transcendence.Arith.Place.Value

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith NumberField
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K]

/-- At any place above a prime not dividing the denominator, its absolute
value is exactly one. This uses the valuation normalized over ℚ. -/
theorem unit_of_avoids (w : FinPlace K) {m : ℕ} (h : ¬ w.resPrime.val ∣ m) :
    w.abv (m : K) = 1 := by
  have hu := (w.abv_eq_one_iff (m : 𝓞 K)).2 (mt (w.natCast_mem m).1 h)
  simpa [RingOfIntegers.coe_eq_algebraMap] using hu

/-- A uniform finite-place estimate for any multiple of the residue prime. -/
theorem multiple_bound (w : FinPlace K) {m : ℕ} (h : w.resPrime.val ∣ m) :
    w.abv (m : K) ≤ (2 : ℝ)⁻¹ := by
  obtain ⟨a,rfl⟩ := h
  have ha : w.abv (a : K) ≤ 1 := by
    simpa [RingOfIntegers.coe_eq_algebraMap] using w.abv_le_one (a : 𝓞 K)
  rw [Nat.cast_mul, map_mul]
  apply (mul_le_of_le_one_right (w.abv.nonneg _) ha).trans
  rw [w.abv_resPrime]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast w.resPrime.property.two_le)

/-- Choose a single positive exponent for all primes above the specified
rational primes. If S is empty the integer in the formula equals one. -/
theorem finite_power (S : Finset Nat.Primes) {R : ℝ} (hR : 0 < R) :
    ∃ k : ℕ, 0 < k ∧ ∀ w : FinPlace K, w.resPrime ∈ S →
      w.abv (((∏ p ∈ S, p.val) ^ k : ℕ) : K) ≤ Real.exp (-R) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.exp R) (show (1 : ℝ) < 2 by norm_num)
  have hk0 : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hk
    exact hk.not_ge (Real.one_le_exp_iff.mpr hR.le)
  refine ⟨k, hk0, fun w hw => ?_⟩
  have h := multiple_bound w (Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val) hw)
  rw [Nat.cast_pow, map_pow, Real.exp_neg]
  apply (pow_le_pow_left₀ (w.abv.nonneg _) h k).trans
  rw [inv_pow]
  exact inv_anti₀ (Real.exp_pos _) hk.le

/-- Prices 2.12. Take the set S of rational primes below A and build C₀
from its product. Infinite places contribute no primes. -/
theorem finite_data (A : Finset (Place K)) {R : ℝ} (hR : 0 < R) :
    ∃ (S : Finset Nat.Primes) (C : ℕ), 0 < C ∧
      ∀ w : FinPlace K, Place.fin w ∈ A →
        w.resPrime ∈ S ∧ w.abv (C : K) ≤ Real.exp (-R) := by
  let S := Finset.eraseNone (A.image Place.base)
  obtain ⟨k,_,hk⟩ := finite_power (K := K) S hR
  refine ⟨S, (∏ p ∈ S, p.val) ^ k,
    pow_pos (Finset.prod_pos fun p _ => p.property.pos) _, fun w hw => ?_⟩
  have h : w.resPrime ∈ S := Finset.mem_eraseNone.mpr
    (Finset.mem_image.mpr ⟨Place.fin w, hw, rfl⟩)
  exact ⟨h, hk w h⟩

end
end Erdos366.Prices.Approx
