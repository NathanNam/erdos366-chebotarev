import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Data.Nat.PrimeFin

namespace Erdos366.Prices.Approx
open Real
noncomputable section
set_option autoImplicit false

/-- Product over a finite set of distinct auxiliary rational primes. -/
def primeProduct (P : Finset Nat.Primes) (e : Nat.Primes → ℕ) : ℕ :=
  ∏ p ∈ P, p.val ^ e p

theorem primeProduct_pos (P : Finset Nat.Primes) (e : Nat.Primes → ℕ) :
    0 < primeProduct P e :=
  Finset.prod_pos (fun p _ => pow_pos p.property.pos _)

theorem primeProduct_log (P : Finset Nat.Primes) (e : Nat.Primes → ℕ) :
    log (primeProduct P e : ℝ) = ∑ p ∈ P, (e p : ℝ) * log (p.val : ℝ) := by
  unfold primeProduct
  rw [Nat.cast_prod, log_prod]
  · simp only [Nat.cast_pow, log_pow]
  · exact fun p _ => (Nat.cast_pos.mpr (pow_pos p.property.pos _)).ne'

/-- Each p-adic norm sees exactly the corresponding prime power. -/
theorem primeProduct_norm (P : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (p : Nat.Primes) :
    padicNorm p.val (primeProduct P e : ℚ) =
      if p ∈ P then ((p.val : ℚ)⁻¹) ^ e p else 1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let f : ℚ →* ℚ := ⟨⟨padicNorm p.val, padicNorm.one⟩, padicNorm.mul⟩
  have off (q : Nat.Primes) (hne : q ≠ p) : f (q.val : ℚ) ^ e q = 1 := by
    let : Fact q.val.Prime := ⟨q.property⟩
    have h : p.val ≠ q.val := fun he => hne (Subtype.ext he.symm)
    change padicNorm p.val q.val ^ e q = 1
    rw [padicNorm.padicNorm_of_prime_of_ne h, one_pow]
  change f (primeProduct P e : ℚ) = _
  unfold primeProduct
  simp only [Nat.cast_prod, Nat.cast_pow, map_prod, map_pow]
  split
  next hp =>
    rw [Finset.prod_eq_single p (fun q _ h => off q h) (fun h => (h hp).elim)]
    exact congrArg (fun x : ℚ => x ^ e p) (padicNorm.padicNorm_p p.property.one_lt)
  next hp =>
    exact Finset.prod_eq_one (fun q hq => off q (fun he => hp (he ▸ hq)))

theorem primeProduct_support (P : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (p : Nat.Primes) (h : p.val ∣ primeProduct P e) : p ∈ P := by
  let : Fact p.val.Prime := ⟨p.property⟩
  by_contra hp
  exact (padicNorm.nat_eq_one_iff _).mp ((primeProduct_norm P e p).trans (ite_eq_right hp)) h

theorem primeProduct_aux (P : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    {p : Nat.Primes} (hp : p ∈ P) :
    log (padicNorm p.val (1 / (primeProduct P e : ℚ)) : ℝ) =
      (e p : ℝ) * log (p.val : ℝ) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  rw [padicNorm.div, padicNorm.one, primeProduct_norm, ite_eq_left hp, one_div,
    inv_pow, inv_inv, Rat.cast_pow, Rat.cast_natCast, log_pow]

end
end Erdos366.Prices.Approx
