import B3Statement

namespace Erdos366.Prices.Cone
open Erdos366.Prices.Body OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K I D A B Z : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- One tap of each input at a common point. -/
def standard (X : I → Type) (d x : ∀ i, X i) : K := if x = d then 1 else 0

/-- The ungrouped rear legs. -/
def rearLayout (X J : I → Type) (z : ∀ i, J i → Plane) :
    Layout Plane (∀ i, J i → X i) :=
  Layout.pi fun i => Layout.pi fun j => Layout.atom (z i j) (X i)

def backs (X J : I → Type) (d : ∀ i, X i) (y : ∀ i, J i → X i) : K :=
  if y = (fun i _ => d i) then 1 else 0

end
end Erdos366.Prices.Cone
