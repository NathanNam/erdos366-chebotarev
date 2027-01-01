import L211Log

namespace Erdos366.Prices.LocalCost
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

local notation "Qbar" => AlgebraicClosure ℚ

/-- Apply the integral budget to the cleared test and retain a finite
prime set containing every divisor of the denominator. Only the primes
in S contribute to the requested loss. The error is paid on all of J. -/
theorem finite_budget {G : Functional circleWidth (trivAV Qbar)}
    {ρ : PairLaws Qbar} {t : ℝ}
    (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (hb : Budget G ρ) (ht : 0 < t)
    (f : ∀ v : FinPlace ℚ, LocalPair Qbar v t → ℝ)
    (hf : ∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair Qbar v t)))
    (T : Test Qbar) {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {e : ℝ}
    (S J : Finset Nat.Primes) (hs : S ⊆ J)
    (hj : ∀ p : Nat.Primes, p.val ∣ N → p ∈ J)
    (h : ∀ p ∈ J, ∀ᵐ q ∂(induced ρ ht (primeIndex.symm p) : Measure _),
      (if p ∈ S then f (primeIndex.symm p) q else 0) ≤
        (gap G T q + t * Real.log ((primeIndex.symm p).abv (N:ℚ))) / n + e) :
    (∑ p ∈ S, ∫ q, f (primeIndex.symm p) q ∂(induced ρ ht (primeIndex.symm p) : Measure _)) ≤
      t / n * (hInfinity T - Real.log N) + J.card * e := by
  have aux (p : Nat.Primes) (hp : p ∈ J) :
      (if p ∈ S then ∫ q, f (primeIndex.symm p) q
        ∂(induced ρ ht (primeIndex.symm p) : Measure _) else 0) ≤
      (expected G ρ T ht (primeIndex.symm p) +
        t * Real.log ((primeIndex.symm p).abv (N:ℚ))) / n + e := by
    let v := primeIndex.symm p
    let c := t * Real.log (v.abv (N:ℚ))
    have hl : Integrable (fun q => if p ∈ S then f v q else 0)
        (induced ρ ht v : Measure (LocalPair Qbar v t)) := by
      by_cases hps : p ∈ S
      · simpa only [hps, ↓reduceIte] using hf v
      simp only [hps, ↓reduceIte]
      exact integrable_const _
    have hg := (hb T t ht).1 v
    have hm : Integrable (fun q => gap G T q + c)
        (induced ρ ht v : Measure (LocalPair Qbar v t)) := hg.add (integrable_const c)
    have hu := hm.div_const (n : ℝ)
    have bound :
        (∫ q, (if p ∈ S then f v q else 0)
          ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ≤
        ∫ q, (gap G T q + c) / n + e ∂(induced ρ ht v : Measure (LocalPair Qbar v t)) :=
      integral_mono_ae hl (hu.add (integrable_const e)) (h p hp)
    rw [integral_add hu (integrable_const e), integral_div, integral_add hg (integrable_const c),
      integral_const, integral_const, probReal_univ, one_smul, one_smul] at bound
    by_cases hps : p ∈ S <;> simpa only [hps, ↓reduceIte, integral_zero, expected, c, v] using bound
  have hsum := Finset.sum_le_sum aux
  have hset : J.filter (· ∈ S) = S := by
    ext p
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hps => hs hps
  rw [← Finset.sum_filter, hset, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, cancel_nat hN J hj,
    Finset.sum_const, nsmul_eq_mul] at hsum
  refine hsum.trans (add_le_add_left ?_ _)
  obtain ⟨summ,bnd⟩ := prime_budget hb T ht
  have hs' := (summ.sum_le_tsum J (fun p _ => expected_nn hi hd T ht (primeIndex.symm p))).trans bnd
  exact (div_le_div_of_nonneg_right (add_le_add_left hs' _)
    (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).le).trans_eq (by ring)

end
end Erdos366.Prices.LocalCost
