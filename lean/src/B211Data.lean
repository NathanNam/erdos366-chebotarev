import B211Transfer
import B211Geo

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

/-- One presentation, with its own finite index type at each place.
A true flag keeps the extra variable formal. A false flag sets it to one. -/
structure Present (K X ν : Type) [Field K] where
  S : X → MvPolynomial (Option ν) K
  idx : Type
  [finite : Fintype idx]
  formal : idx → Bool
  u : idx → Option ν → ℝ
  mass : idx → ℝ
  M : ℝ
  shift_zero : ∀ j, formal j = false → u j none = 0
  nonneg : ∀ j, 0 ≤ mass j

attribute [instance] Present.finite

def valid (T : X → MvPolynomial ν K) (t : ℝ) (D : ℕ)
    (v : InfinitePlace K) (p : Present K X ν) : Prop :=
  atOne p.S = T ∧ (∀ x, (p.S x).totalDegree ≤ D) ∧
  (∀ z : Option ν → ℂ, (∀ j, ‖z j‖ = Real.exp ((t⁻¹ • ∑ a, p.mass a • p.u a) j)) →
    Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding z (p.S x)‖ ^ 2) ≤ Real.exp p.M)

def amount (i : K →+* A) (H : Family ν A) (J : Family (Option ν) A)
    (L : Layout Plane X) (T : X → MvPolynomial ν K)
    (w : ν → ℝ) (p : Present K X ν) (t : ℝ) : ℝ :=
  let C := polyValue H L (MvPolynomial.map i ∘ T) w
  let c := prices H J L (MvPolynomial.map i ∘ T) (MvPolynomial.map i ∘ p.S) w p.formal p.u
  t * p.M + ∑ j, p.mass j * (c j - C)

def cutSet (i : K →+* A) (H : Family ν A) (J : Family (Option ν) A)
    (L : Layout Plane X) (T : X → MvPolynomial ν K)
    (w : ν → ℝ) (p : Present K X ν) (D n : ℕ)
    (d : ν →₀ ℕ) (δ : ℝ) : Finset ℕ :=
  let C := polyValue H L (MvPolynomial.map i ∘ T) w
  let c := prices H J L (MvPolynomial.map i ∘ T) (MvPolynomial.map i ∘ p.S) w p.formal p.u
  removed d n D C δ c p.u

def cuts (i : K →+* A) (H : Family ν A) (J : Family (Option ν) A)
    (L : Layout Plane X) (T : X → MvPolynomial ν K)
    (w : ν → ℝ) (p : InfinitePlace K → Present K X ν) (D n : ℕ)
    (d : ν →₀ ℕ) (δ : ℝ) : Place K → (Fin n → X) → K :=
  atInf fun v => correction (p v).S n d (cutSet i H J L T w (p v) D n d δ)

variable {p : InfinitePlace K → Present K X ν}

theorem cuts_allowed (hc : Control (fun v => (p v).S) D a F)
    (i : K →+* A) (H : Family ν A) (J : Family (Option ν) A)
    (L : Layout Plane X) (T : X → MvPolynomial ν K)
    (w : ν → ℝ) (n : ℕ) (d : ν →₀ ℕ) (δ : ℝ) :
    Allowed a n F (cuts i H J L T w p D n d δ) :=
  allowed hc n d (fun v => cutSet i H J L T w (p v) D n d δ)
    (fun _ => Finset.filter_subset _ _)


end
end Erdos366.Prices.Other
