import L211Primes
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

def request (U : Finset (FinPlace K)) (a : ℕ) (M t : ℝ) : ℝ :=
  M/t + ∑ z ∈ U, |Real.log (z.abv (a : K))|

theorem enough (ht : 0 < t) (hF : 0 ≤ F) (he : request U a M t ≤ E)
    (z : FinPlace K) (hz : z ∈ U) :
    M ≤ t * (precision K F E + Real.log (z.abv (a : K))) := by
  have h := Finset.single_le_sum (f := fun y : FinPlace K => |Real.log (y.abv (a : K))|)
    (fun _ _ => abs_nonneg _) hz
  unfold request at he
  rw [mul_comm, ← div_le_iff₀ ht]
  unfold precision
  linarith only [hF, h, he, neg_le_abs (Real.log (z.abv (a : K))),
    abs_nonneg (Real.log (infinity K).card)]

theorem rate (ht : 0 < t) (hδ : 0 < δ) (hF : 0 ≤ F) (he : request U a M t ≤ E)
    (hr : r ≤ M) (ha : ∀ z : FinPlace K, z.resPrime.val ∣ a → z ∈ U)
    (hav : Avoids U P) (hc : ChoiceAt U P a n m F E δ t c)
    (z : FinPlace K) (hz : z ∈ U ∨ z.resPrime ∈ P ∧ r = 0)
    {v : Place K} (hv : v ∈ infinity K) :
    t * (Real.log (z.abv (-c v)) - Real.log (z.abv ((a:K)^n))) ≤
      n * (δ/2) - n*r := by
  obtain ⟨hnz,hu,hp⟩ := hc.2.2.2.1 v hv
  rw [map_pow, Real.log_pow, map_neg_eq_map]
  rcases hz with hz | ⟨hz,rfl⟩
  · have hδn : 0 ≤ (n:ℝ) * (δ / 2) := by positivity
    have h := (Real.log_le_iff_le_exp (z.abv.pos hnz)).mpr (hu z hz)
    have h' := hr.trans (enough ht hF he z hz)
    linarith only [hδn, mul_le_mul_of_nonneg_left h ht.le, mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg n)]
  · have h := (Real.log_le_iff_le_exp (z.abv.pos hnz)).mpr (hp z hz)
    rw [unit_of_avoids z (fun h => hav z (ha z h) hz),Real.log_one]
    convert mul_le_mul_of_nonneg_left h ht.le using 1
    · ring
    field_simp
    ring

end
end Erdos366.Prices.LocalCost
