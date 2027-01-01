/-
One lemma copied from Mathlib master (commit 61e98f632101feebd747533ec2eaa116c1c7bd25, 24 December 2026)
that is absent from the Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612 pinned by this
project, as needed by `PntWeak` (Mathlib's `Mathlib/NumberTheory/LSeries/WeakPNT.lean`).
Mathlib is released under the Apache 2.0 license. The header of the source file reads:

* `Mathlib/NumberTheory/Chebyshev.lean`:
  Copyright (c) 2025 Alastair Irving. Authors: Alastair Irving, Terry Tao, Ruben Van de Velde

The statement and proof are unchanged.
-/
module

public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
open scoped Nat.Prime

namespace Chebyshev

/-- Chebyshev's bound `∑ i < N, Λ i ≤ c N` with an explicit constant. -/
theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

end Chebyshev
