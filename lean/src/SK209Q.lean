import SK197Raw
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Field.GeomSum

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

/-- The same primitive element gives a full cycle at every complex
embedding. No choice of generator in the target is imposed. -/
theorem primitivePlace209 {K : Type} [Field K] {ω : K} {N : ℕ}
    (h : IsPrimitiveRoot ω N) (φ : K →+* ℂ) : IsPrimitiveRoot (φ ω) N :=
  h.map_of_injective φ.injective

variable {N : ℕ} {ω : ℂ}

/-- Cancellation for every nonconstant mode below the cycle length. -/
theorem mode209 (hw : IsPrimitiveRoot ω N) {k : ℕ} (hk : k ≠ 0) (hlt : k < N) :
    (∑ j ∈ Finset.range N, (ω ^ j) ^ k) = 0 := by
  simp_rw [fun j => pow_right_comm ω j k]
  rw [geom_sum_eq (hw.pow_ne_one_of_pos_of_lt hk hlt),
    pow_right_comm ω k N,hw.pow_eq_one,one_pow,sub_self,zero_div]

/-- Exact finite quadrature. The strict degree bound excludes all
positive multiples of N, which would contribute another constant. -/
theorem cycleSum209 (hn : 0 < N) (hw : IsPrimitiveRoot ω N)
    (P : Polynomial ℂ) (hP : P.natDegree < N) :
    (∑ j : Fin N, P.eval (ω ^ j.val)) = P.coeff 0 * (N : ℂ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => P.eval (ω ^ j))]
  simp_rw [Polynomial.eval_eq_sum_range' hP]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp [mul_comm]
  · intro k hk hk0
    rw [← Finset.mul_sum,mode209 hw hk0 (Finset.mem_range.mp hk),mul_zero]

theorem quadrature209 (hn : 0 < N) (hw : IsPrimitiveRoot ω N)
    (P : Polynomial ℂ) (hP : P.natDegree < N) :
    (𝔼 j : Fin N, P.eval (ω ^ j.val)) = P.coeff 0 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,cycleSum209 hn hw P hP,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- A one-sided uniform approximation suffices to remove the phase.
This is conditional on the pointwise bound, with no analytic assumption
on how it was obtained. -/
theorem phaseUpper209 (hn : 0 < N) (hw : IsPrimitiveRoot ω N)
    (P : Polynomial ℂ) (hP : P.natDegree < N) (h0 : P.eval 0 = 0)
    (f : Fin N → ℝ) {δ : ℝ} (he : ∀ j, f j ≤ (P.eval (ω ^ j.val)).re + δ) :
    (𝔼 j, f j) ≤ δ := by
  have hs := cycleSum209 hn hw P hP
  rw [P.coeff_zero_eq_eval_zero,h0,zero_mul] at hs
  have hr : (∑ j : Fin N, (P.eval (ω ^ j.val)).re) = 0 := by
    have hh := congrArg Complex.reCLM hs
    rw [map_sum,map_zero] at hh
    exact hh
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)).trans ?_
  rw [Finset.sum_add_distrib,hr,zero_add,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem phaseError209 (hn : 0 < N) (hw : IsPrimitiveRoot ω N)
    (P : Polynomial ℂ) (hP : P.natDegree < N) (h0 : P.eval 0 = 0)
    (f : Fin N → ℝ) {δ : ℝ} (he : ∀ j, |f j - (P.eval (ω ^ j.val)).re| ≤ δ) :
    (𝔼 j, f j) ≤ δ :=
  phaseUpper209 hn hw P hP h0 f fun j => sub_le_iff_le_add'.mp (abs_le.mp (he j)).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.primitivePlace209
#print axioms Erdos366.Skeleton.Neutral.mode209
#print axioms Erdos366.Skeleton.Neutral.cycleSum209
#print axioms Erdos366.Skeleton.Neutral.quadrature209
#print axioms Erdos366.Skeleton.Neutral.phaseUpper209
#print axioms Erdos366.Skeleton.Neutral.phaseError209
