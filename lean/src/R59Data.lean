import E59Drop
import T5Finite

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}

abbrev Space (D : Type) (Z : I → Type) (B : I → Finset Plane) :=
  (D × D) × (∀ i, ↥(B i) → Z i)

def layout (a b : Plane) (D : Type) (Z : I → Type) (B : I → Finset Plane) :
    Layout Plane (Space D Z B) :=
  (Layout.wire a b D).prod (Layout.pi fun i => Tap.sites (B i) (Z i))

def standard (g : D → ∀ i, Z i) (B : I → Finset Plane) (K : Type) [Field K]
    (s : Finset I) (x : Space D Z B) : K :=
  if ∀ i ∈ s, ∀ j, x.2 i j = g x.1.1 i then wire D K x.1 else 0

def label (x : Space D Z B) : D := x.1.1

def fee (a b : Plane) (Z : I → Type) (B : I → Finset Plane) (i : I) : ℝ :=
  (circleWidth ({a,b} ∪ B i) - dist a b) * Real.log (Nat.card (Z i))

end
end Erdos366.Rear
