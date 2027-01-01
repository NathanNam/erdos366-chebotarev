import L211Point

namespace Erdos366.Prices.LocalCost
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
open Erdos366.Prices.Other

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}
variable {U : Finset (FinPlace K)} {P : Finset Nat.Primes}
variable {m : ℕ} {c : Place K → K}
variable {A : Type} [Field A] [CharZero A] [Fintype X]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A} {i : K →+* A}
variable {s : Finset Plane} {w : ν → ℝ} {d : ν →₀ ℕ}
variable {T : X → MvPolynomial ν K}
variable {p : InfinitePlace K → Present K X ν}
variable {ρ : PairLaws A} {u : FinPlace ℚ} {q : LocalPair A u t}
variable {M r : ℝ}
variable {R : ∀ v : FinPlace ℚ, LocalPair A v t → Family ν A}
variable {S : Finset Nat.Primes}

def mean (g : InfinitePlace K → ℝ) : ℝ :=
  ∑ v : InfinitePlace K, (Place.inf v).weight * g v

def mass (p : InfinitePlace K → Present K X ν) (v : InfinitePlace K) : ℝ :=
  ∑ j, (p v).mass j

def costs (i : K →+* A) (H : Family ν A) (J : Family (Option ν) A)
    (L : Layout Plane X) (T : X → MvPolynomial ν K) (w : ν → ℝ)
    (p : InfinitePlace K → Present K X ν) (t : ℝ) (v : InfinitePlace K) : ℝ :=
  Other.amount i H J L T w (p v) t

theorem average_bound {f g h : InfinitePlace K → ℝ} {b e ε : ℝ}
    (H : ∀ v, b * f v ≤ g v + δ * h v + e + ε) :
    b * mean f ≤ mean g + δ * mean h + e + ε := by
  calc
    _ ≤ mean (fun v => g v + δ * h v + e + ε) := by
      unfold mean
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (H v) (Place.inf v).weight_pos.le
    _ = _ := by
      simp only [mean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, weights, one_mul]
      rw [Finset.mul_sum]
      congr 3
      apply Finset.sum_congr rfl
      intros
      ring

theorem infinity_bound [Algebra.IsAlgebraic ℚ A]
    (hres : Result i H J L T w p G s U P a D n m E δ t d c) :
    let V := coeff (tpow T n) d
    let Z := cuts i H J L T w p D n d δ
    let W := corrected (infinity K) c V Z
    ∀ (_hw : W ≠ 0) {N : ℕ} (_ : 0 < N) (hnw : (N : K) • W ≠ 0)
      (hint : ∀ x, IsIntegral ℤ ((N : K) * W x)),
      t / n * (hInfinity (liftTest i ⟨Fin n → X, inferInstance,L.pow n,
        (N:K) • W,hnw,hint⟩) - Real.log N) ≤ mean (costs i H J L T w p t) +
          δ * mean (mass p) + overheadAux t D n + t / n * Real.log 2 := by
  intro V Z W hw N hn hnw hint
  rw [height_scaled i _ W hw hn hnw hint,add_sub_cancel_left]
  exact average_bound (f := fun v => Real.log (placeNorm (.inf v) W)) hres.2.2.2.2.2

theorem send_power (t B δ C : ℝ) (D j k : ℕ) (K : Type) [Field K] [NumberField K]
    (s : Finset Plane) :
    Tendsto (fun n : ℕ => B + δ * C + overheadAux t D n + t / n * Real.log 2 +
      j * penalty K s D k n) atTop (𝓝 (B + δ * C)) := by
  have he : Tendsto (overhead s D k) atTop (𝓝 0) :=
    error_zero (circleWidth s) D k
  have he' : Tendsto (penalty K s D k) atTop (𝓝 0) := by
    unfold penalty
    simpa only [mul_zero,zero_add] using
      (he.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat (2 * widthCost K s))
  simpa only [add_zero, mul_zero, zero_mul] using
    (((aux_zero t D).const_add (B + δ*C)).add
    ((tendsto_const_div_atTop_nhds_zero_nat t).mul_const (Real.log 2))).add
      (he'.const_mul (j:ℝ))

end
end Erdos366.Prices.LocalCost
