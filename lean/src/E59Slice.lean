import E59Count

namespace Erdos366.Empirical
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
open Erdos366.Prices.LocalCost

variable {K A X D ν : Type} [Field K] [Field A]
variable {k : ℕ} {f : X → D} {a : Plane} {L : Layout Plane X} {s : Finset Plane}
variable {T : X → MvPolynomial ν K} {h : D → Fin (k+1)}

/-- All words with the specified histogram. -/
def wordsOf [Fintype D] (h : D → Fin (k+1)) : Finset (Fin k → D) :=
  Finset.univ.filter (fun w => hist w = h)

def slice {R : Type} [CommMonoidWithZero R] (f : X → D) (k : ℕ) (h : D → Fin (k+1))
    (T : X → R) : (Fin k → X) → R :=
  fun x => if hist (f ∘ x) = h then tpow T k x else 0

end
end Erdos366.Empirical
