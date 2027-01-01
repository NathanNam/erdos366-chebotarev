/-
Lemmas copied from Mathlib master (commit 61e98f632101feebd747533ec2eaa116c1c7bd25, 24 December 2026)
that are absent from the Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612 pinned by this
project. Mathlib is released under the Apache 2.0 license. Each block below names the Mathlib file it
comes from; the headers of those files read:

* `Mathlib/Analysis/Calculus/ContDiff/Operations.lean`:
  Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel, Floris van Doorn
* `Mathlib/Analysis/Calculus/BumpFunction/Basic.lean`:
  Copyright (c) 2020 Sébastien Gouëzel. Authors: Sébastien Gouëzel, Yury Kudryashov
* `Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean`:
  Copyright (c) 2022 Moritz Doll. Authors: Moritz Doll

Statements and proofs are unchanged unless a comment says otherwise.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open scoped NNReal Nat ContDiff Pointwise Topology
open Set Fin Filter Function

/-! ### From `Mathlib/Analysis/Calculus/ContDiff/Operations.lean`, sections `AddConst` and `SubConst` -/

section AddSubConst

universe uE uF

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {x : E}

theorem iteratedFDerivWithin_add_const_apply {i : ℕ} (hi : 1 ≤ i) {f : E → F}
    (hu : UniqueDiffOn 𝕜 s) (hx : x ∈ s) (c : F) :
    iteratedFDerivWithin 𝕜 i (fun x ↦ f x + c) s x = iteratedFDerivWithin 𝕜 i f s x := by
  induction i, hi using Nat.le_induction generalizing x with
  | base =>
    ext
    simp [iteratedFDerivWithin_one_apply (hu.uniqueDiffWithinAt hx)]
  | succ i hi IH =>
    ext h
    calc
      iteratedFDerivWithin 𝕜 (i + 1) (fun x ↦ f x + c) s x h =
          fderivWithin 𝕜 (iteratedFDerivWithin _ i (fun x ↦ f x + c) s) s x (h 0) (Fin.tail h) :=
        iteratedFDerivWithin_succ_apply_left _
      _ = fderivWithin _ (iteratedFDerivWithin _ i f s) s x (h 0) (Fin.tail h) := by
        rw [fderivWithin_congr' _ hx]
        exact fun y hy ↦ IH hy

theorem iteratedFDeriv_add_const_apply {i : ℕ} (hi : 1 ≤ i) {f : E → F} (c : F) :
    iteratedFDeriv 𝕜 i (fun x ↦ f x + c) x = iteratedFDeriv 𝕜 i f x := by
  simp_rw [← iteratedFDerivWithin_univ]
  apply iteratedFDerivWithin_add_const_apply hi (by simp) (by simp)

theorem iteratedFDerivWithin_sub_const_apply {i : ℕ} (hi : 1 ≤ i) {f : E → F}
    (hu : UniqueDiffOn 𝕜 s) (hx : x ∈ s) (c : F) :
    iteratedFDerivWithin 𝕜 i (fun x ↦ f x - c) s x = iteratedFDerivWithin 𝕜 i f s x := by
  simp_rw [sub_eq_add_neg]
  apply iteratedFDerivWithin_add_const_apply hi hu hx

theorem iteratedFDeriv_sub_const_apply {i : ℕ} (hi : 1 ≤ i) {f : E → F} (c : F) :
    iteratedFDeriv 𝕜 i (fun x ↦ f x - c) x = iteratedFDeriv 𝕜 i f x := by
  simp_rw [← iteratedFDerivWithin_univ]
  apply iteratedFDerivWithin_sub_const_apply hi (by simp) (by simp)

end AddSubConst

/-! ### From `Mathlib/Analysis/Calculus/BumpFunction/Basic.lean`

Mathlib master tags these four existing lemmas `@[fun_prop]`. Only the attribute is added here. -/

attribute [fun_prop] ContDiffBump.contDiff ContDiffBump.contDiffAt ContDiffBump.contDiffWithinAt
  ContDiffBump.continuous

/-! ### From `Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean`, section `Seminorms` -/

namespace SchwartzMap

variable {𝕜 E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
variable (𝕜)

theorem norm_fderiv_le_seminorm (f : 𝓢(E, F)) (x₀ : E) :
    ‖fderiv ℝ f x₀‖ ≤ (SchwartzMap.seminorm 𝕜 0 1) f := by
  rw [← norm_iteratedFDeriv_one]
  exact norm_iteratedFDeriv_le_seminorm 𝕜 f 1 x₀

/-- Mean value inequality for Schwartz functions. -/
theorem norm_sub_le_seminorm_mul_norm (g : 𝓢(E, F)) {x y : E} :
    ‖g y - g x‖ ≤ (SchwartzMap.seminorm 𝕜 0 1 g) * ‖y - x‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
  · fun_prop
  · grind [norm_fderiv_le_seminorm]
  · exact convex_univ
  · simp
  · simp

end SchwartzMap
