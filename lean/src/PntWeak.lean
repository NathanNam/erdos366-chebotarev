/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/
/-
Backport note. This is `Mathlib/NumberTheory/LSeries/WeakPNT.lean` from Mathlib master (commit
61e98f632101feebd747533ec2eaa116c1c7bd25, 24 December 2026), compiled against the Mathlib revision
d13f23b723b8a846827a245b89c10fc7d3f11612. Two changes: the import of
`Mathlib.NumberTheory.LSeries.WienerIkehara` is replaced by the local copies `PntWienerIkehara` and
`PntCompat3`, and the file is cut after `Chebyshev.isEquivalent_psi_id`. The later corollaries of
the original (the `θ` and `π` forms, primes in progressions, primes in short intervals, `lcm` and
primorial asymptotics) need further lemmas absent from the pinned revision and are not used here.
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP

import PntWienerIkehara
import PntCompat3

/-!
# The weak prime number theorem

We deduce the prime number theorem, and its version for primes in arithmetic progressions, from
the Wiener–Ikehara Tauberian theorem `WienerIkehara.tendsto_sum_div`.

Here `ψ x = ∑ n ≤ x, Λ n` and `θ x = ∑ p ≤ x, log p` (the sum running over primes) are the
Chebyshev functions `Chebyshev.psi` and `Chebyshev.theta`.

## Main results

* `ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`: the von Mangoldt form of the
  prime number theorem in arithmetic progressions: for `a` coprime to `q`,
  `∑ n ≤ x, n ≡ a [MOD q], Λ n = x / φ q + o(x)`.
* `Chebyshev.isEquivalent_psi_id`: the `ψ`-form of the prime number theorem, `ψ x ~ x`
  (equivalently `Chebyshev.tendsto_psi_div_atTop`, `ψ x / x → 1`); this is the `q = 1` case of
  the previous result.
* `Chebyshev.isEquivalent_theta_id`: the `θ`-form, `θ x ~ x`.
* `Nat.isEquivalent_primeCounting`: **the prime number theorem** `π x ~ x / log x`, deduced
  from the `θ`-form by Abel summation (`Chebyshev.isLittleO_primeCounting_mul_log_sub_theta`).
* `Nat.isEquivalent_card_prime_modEq`: **the prime number theorem in arithmetic progressions**:
  for `a` coprime to `q`, the number of primes `p ≤ x` with `p ≡ a [MOD q]` is asymptotic to
  `x / (φ q * log x)`.
* `Nat.eventually_exists_prime_mem_Ioc`: for every `ε > 0` and every sufficiently large `x`, there
  is a prime in `(x, (1 + ε) * x]`; `Nat.eventually_exists_prime_mem_Ioc_sub` gives one in
  `((1 - ε) * x, x]`.
* `Nat.isEquivalent_nth_prime_succ`: consecutive primes are asymptotically equal, `pₙ₊₁ ~ pₙ`.
* `Nat.isEquivalent_log_primorial_id`: `log (primorial n) ~ n`.
* `Nat.isEquivalent_log_lcmUpto_id`: `log (Nat.lcmUpto n) ~ n`.

## Future directions

* Versions of `Nat.eventually_exists_prime_mem_Ioc` and `Nat.eventually_exists_prime_mem_Ioc_sub`
  for arithmetic progressions
* Showing that the nth prime is asymptotic to `n * log n`

Note though that all the results here could eventually be superseded by other approaches to the
prime number theorem with stronger error terms.
-/

public section

open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form, stated for a unit
`a` of `ZMod q`: the average of `residueClass a` over `[0, x]` tends to `(φ q)⁻¹`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (φ q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    { nonneg := residueClass_nonneg a
      sum_range_le N :=
        (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N)
      continuousOn := continuousOn_LFunctionResidueClassAux a
      eqOn s hs := by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring }

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form.  For `a` coprime
to `q`, the von Mangoldt function summed over `n ≤ x` with `n ≡ a [MOD q]` grows like
`x / φ q`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (φ q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

namespace Chebyshev

/-- **The prime number theorem, `ψ` form**: `ψ x / x → 1` as `x → ∞`, where
`ψ x = ∑ n ≤ x, Λ n` is the Chebyshev function `Chebyshev.psi`. -/
theorem tendsto_psi_div_atTop : Tendsto (fun x ↦ ψ x / x) atTop (𝓝 1) := by
  simpa [Nat.modEq_one, totient_one, psi_eq_sum_Icc] using
    tendsto_sum_modEq_div_atTop (q := 1) (a := 0) (by simp)

/-- **The prime number theorem, `ψ` form**: `ψ x ∼ x`, where `ψ x = ∑ n ≤ x, Λ n` is the
Chebyshev function `Chebyshev.psi`. -/
theorem isEquivalent_psi_id : ψ ~[atTop] id := by
  rw [isEquivalent_iff_tendsto_one (by exact eventually_ne_atTop 0)]
  exact tendsto_psi_div_atTop.congr (by simp)

end Chebyshev
