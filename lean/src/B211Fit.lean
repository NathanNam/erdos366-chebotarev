import B211Lattice

namespace Erdos366.Prices.Other
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}
variable {U : Finset (FinPlace K)} {P : Finset Nat.Primes}
variable {m : ℕ} {c : Place K → K}

/-- The auxiliary primes are chosen once, before the power and
before any choice of discarded terms or coefficient tensor. -/
def Avoids (U : Finset (FinPlace K)) (P : Finset Nat.Primes) : Prop :=
  ∀ w ∈ U, w.resPrime ∉ P

def Fits [Fintype Y] (U : Finset (FinPlace K)) (P : Finset Nat.Primes)
    (a n m : ℕ) (E δ t : ℝ) (c : Place K → K)
    (V : Y → K) (Z : Place K → Y → K) : Prop :=
  let W := corrected (infinity K) c V Z
  (∀ y, IsIntegral ℤ (((a^n*m : ℕ) : K) * W y)) ∧
  (∀ v : InfinitePlace K,
    placeNorm (.inf v) (W - (V - Z (.inf v))) ≤ Real.exp (-E * n)) ∧
  (∀ w ∈ U, placeNorm (.fin w) (W - V) ≤ Real.exp (-E * n)) ∧
  (∀ w ∈ U, ∀ v ∈ infinity K, placeNorm (.fin w) (c v • Z v) ≤ Real.exp (-E * n)) ∧
  (∀ w : FinPlace K, w ∉ U →
    placeNorm (.fin w) W ≤ if w.resPrime ∈ P then Real.exp (n * (δ/(2*t))) else 1) ∧
  (∀ w : FinPlace K, w.resPrime ∈ P → ∀ v ∈ infinity K,
    placeNorm (.fin w) (c v • Z v) ≤ Real.exp (n * (δ/(2*t))))

def precision (K : Type) [Field K] [NumberField K] (F E : ℝ) : ℝ :=
  F + E + |Real.log (infinity K).card| + 1

theorem precise (w : Place K) (hn : 0 < n) (F E : ℝ) :
    arch w (Real.log (infinity K).card) + (-precision K F E * n + n*F) ≤ -E * n := by
  have h : arch w (Real.log (infinity K).card) ≤ |Real.log (infinity K).card| := by
    rw [arch]
    split
    · exact le_abs_self _
    exact abs_nonneg _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold precision
  nlinarith only [h, hn', mul_le_mul_of_nonneg_left hn' (abs_nonneg (Real.log (infinity K).card))]


end
end Erdos366.Prices.Other
