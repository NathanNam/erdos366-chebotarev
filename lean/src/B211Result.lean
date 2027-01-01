import B211Data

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
variable {A : Type} [Field A] [Fintype X]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A} {i : K →+* A}
variable {s : Finset Plane} {w : ν → ℝ} {d : ν →₀ ℕ}
variable {T : X → MvPolynomial ν K}
variable {p : InfinitePlace K → Present K X ν}

/-- A single nonzero corrected tensor, including both sides of the
geometric price estimate, and all the local norm estimates. -/
def Result (i : K →+* A) (H : Family ν A) (J : Family (Option ν) A)
    (L : Layout Plane X) (T : X → MvPolynomial ν K)
    (w : ν → ℝ) (p : InfinitePlace K → Present K X ν)
    (G : Functional circleWidth (trivAV A)) (s : Finset Plane)
    (U : Finset (FinPlace K)) (P : Finset Nat.Primes)
    (a D n m : ℕ) (E δ t : ℝ) (d : ν →₀ ℕ) (c : Place K → K) : Prop :=
    let V := coeff (tpow T n) d
    let Z := cuts i H J L T w p D n d δ
    let W := corrected (infinity K) c V Z
    Picked i G H L T w s D n d ∧ Works i G H J L T w D n d δ ∧
    Fits U P a n m E δ t c V Z ∧ W ≠ 0 ∧
    |(planar G (trivAV_ultra A)).real (L.pow n) (i ∘ W) -
      (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ V)| ≤
      circleWidth s * Real.log ((infinity K).card + 1 : ℝ) ∧
    ∀ v : InfinitePlace K, t / n * Real.log (placeNorm (.inf v) W) ≤
      amount i H J L T w (p v) t + δ * (∑ j, (p v).mass j) + overheadAux t D n +
        t / n * Real.log 2

theorem apply_choice (hc : Control (fun v => (p v).S) D a F)
    (hmc : ChoiceAt U P a n m F E δ t c)
    (hT : ∀ x e, IsIntegral ℤ ((T x).coeff e))
    (i : K →+* A) (H : Family ν A) (J : Family (Option ν) A) (L : Layout Plane X)
    (w : ν → ℝ) (d : ν →₀ ℕ) :
    Fits U P a n m E δ t c (coeff (tpow T n) d) (cuts i H J L T w p D n d δ) := by
  exact hmc.2.2.2.2 _ _ (integral_power T hT n d) (cuts_allowed hc i H J L T w n d δ)

theorem preserve (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hp : Picked i G H L T w s D n d) (hw : Works i G H J L T w D n d δ)
    (hv : ∀ v, valid T t D v (p v))
    (hr : circleWidth s * Real.log ((infinity K).card + 1 : ℝ) < n * (δ/2)) (c : Place K → K) :
    let V := coeff (tpow T n) d
    let Z := cuts i H J L T w p D n d δ
    let W := corrected (infinity K) c V Z
    W ≠ 0 ∧ |(planar G (trivAV_ultra A)).real (L.pow n) (i ∘ W) -
      (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ V)| ≤
      circleWidth s * Real.log ((infinity K).card + 1 : ℝ) := by
  refine corrected_price (G := G) hs ((L.supp_pow n).trans hL) i (infinity K) c
    _ _ hp.1 hr ?_
  intro y hy
  obtain ⟨v,rfl⟩ := split_inf hy
  exact (hw (p v).S (hv v).1 (hv v).2.1 (p v).formal (p v).u (p v).shift_zero).1


end
end Erdos366.Prices.Other
