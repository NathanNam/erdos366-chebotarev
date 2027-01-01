import L211Rate
import L211Witness
import L211Ratio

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

/-- This quantity uses the original vector, without clearing denominators. -/
def loss (G : Functional circleWidth (trivAV A)) (i : K →+* A) (L : Layout Plane X)
    (W : X → K) (q : LocalPair A u t) : ℝ :=
  (planar G (trivAV_ultra A)).real L (i ∘ W) - q.price.real L (i ∘ W)

def widthCost (K : Type) [Field K] [NumberField K] (s : Finset Plane) : ℝ :=
  circleWidth s * Real.log ((infinity K).card + 1 : ℝ)

/-- A cap at the protected primes and a zero floor at auxiliary primes,
up to twice the ordinary sum error. -/
theorem capped_gap (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (ht : 0 < t)
    (hq : q ∈ (induced ρ ht u : Measure (LocalPair A u t)).support)
    (hδ : 0 < δ) (hr : r ≤ M) (ha : 0 < a) (hF : 0 ≤ F)
    (he : request U a M t ≤ E)
    (hu : ∀ z : FinPlace K, z.resPrime.val ∣ a → z ∈ U)
    (hav : Avoids U P) (hc : ChoiceAt U P a n m F E δ t c)
    (z : FinPlace K) (hz : z ∈ U ∨ z.resPrime ∈ P ∧ r = 0)
    (hzq : ∀ x, q.place (i x) = z.abv x)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {V : X → K} {Z : Place K → X → K}
    (hint : Allowed a n F Z)
    (hsmall : ∀ v ∈ infinity K, Z v ≠ 0 →
      (planar G (trivAV_ultra A)).real L (i ∘ Z v) + n * (δ / 2) <
      (planar G (trivAV_ultra A)).real L (i ∘ V))
    (hw : corrected (infinity K) c V Z ≠ 0)
    (hgeo : |(planar G (trivAV_ultra A)).real L (i ∘ corrected (infinity K) c V Z) -
       (planar G (trivAV_ultra A)).real L (i ∘ V)| ≤ widthCost K s) :
    min (loss G i L V q) (n*r) ≤ loss G i L (corrected (infinity K) c V Z) q +
      2 * widthCost K s := by
  have hlow := (abs_le.mp hgeo).1
  unfold widthCost at hlow ⊢
  unfold loss
  rcases local_witness q.price hs hL i (infinity K) c V Z hw with h | ⟨v,hv,hy,h⟩
  · refine (min_le_left _ _).trans ?_
    linarith only [hlow,h]
  refine (min_le_right _ _).trans ?_
  have hb : (a:K)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  have hcv := neg_ne_zero.mpr (hc.2.2.2.1 v hv).1
  have h1 := ratio hi hd ht hq i z hzq L hb hcv hy (hint v hv).1
  have h2 := rate ht hδ hF he hr hu hav hc z hz hv
  linarith only [hlow,h,hsmall v hv hy,h1,h2]

end
end Erdos366.Prices.LocalCost
