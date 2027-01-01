import M4Statement

namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

def Readable (L : Layout Plane X) (F : X → K) (f : X → D) (A : Finset Plane) : Prop :=
  ∀ a ∈ A, ∃ g : X → D, L.At a g ∧ ∀ x, F x ≠ 0 → f x = g x

def copies (F : X → K) (f : X → D) (B : Finset Plane) : X × (↥B → D) → K :=
  fun x => if ∀ j, x.2 j = f x.1 then F x.1 else 0

def sites (B : Finset Plane) (D : Type) : Layout Plane (↥B → D) :=
  Layout.shared (fun j : ↥B => j.val) D

def many [Finite X] [Finite D] (P : Functional circleWidth v)
    (L : Layout Plane X) (F : X → K) (f : X → D) (B : Finset Plane) : WithBot ℝ :=
  P.val (L.prod (sites B D)) (copies F f B)

def value [Fintype D] (P : Functional circleWidth v) (C : Cuts X)
    (F : X → K) (f : X → D) (B : Finset Plane) : WithBot ℝ :=
  ordinary P (C.prod (finiteCut (sites B D))) (copies F f B)

end
end Erdos366.Prices.Tap
