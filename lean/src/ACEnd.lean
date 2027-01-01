import ACBridge
import ACJoint

/-! Prices, Lemma 2.1 (lem:A-convex), on individual labelled legs.
All positions vary independently. Coincident positions are allowed. -/
namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K I X : Type} [Field K] {v : AbsoluteValue K ℝ}

def placed {X : Type} [Finite X] (P : Functional circleWidth v)
    (L : Layout I X) (T : X → K) (z : I → Plane) : WithBot ℝ :=
  P.val (L.map z) T

/-- The source value is real for a nonzero tensor. -/
def amount [Finite X] (P : Functional circleWidth v) (L : Layout I X)
    (T : X → K) (h : T ≠ 0) (z : I → Plane) : ℝ :=
  (placed P L T z).unbot (mt P.zero.mp h)

theorem amount_spec [Finite X] (P : Functional circleWidth v) (L : Layout I X)
    (T : X → K) (h : T ≠ 0) (z : I → Plane) :
    (↑(amount P L T h z) : WithBot ℝ) = P.val (L.map z) T :=
  WithBot.coe_unbot ..

/-- General format. No appeal to the Gaussian formula for circular width. -/
theorem on_layout (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    [Finite X] (L : Layout I X) (T : X → K) (hT : T ≠ 0) :
    ConvexOn ℝ Set.univ (amount P L T hT) ∧
    ∀ (z : I → Plane) (u : Plane), amount P L T hT (fun i => z i + u) = amount P L T hT z := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  have he : amount P L T hT = fun z => p.real (L.map z) T := by
    funext z
    apply WithBot.coe_injective
    rw [amount_spec, ← p.val_eq_real _ hT]
    rfl
  rw [he]
  refine ⟨joint p circleWidth_pair L T, fun z u => ?_⟩
  have hh := translate p circleWidth_pair (L.map z) T u
  rw [← Layout.map_comp] at hh
  exact hh

/-- Give each index its own label before mapping it to the plane. -/
def legs (D : I → Type) : Layout I (∀ i, D i) :=
  Layout.pi (fun i => Layout.atom i (D i))

/-- For any tensor functional and fixed nonzero array, the value is jointly
convex in the positions of its legs and invariant under a common translation. -/
theorem lemma_2_1 (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    [Finite I] (D : I → Type) [∀ i, Finite (D i)] (T : (∀ i, D i) → K) (hT : T ≠ 0) :
    ConvexOn ℝ Set.univ (amount P (legs D) T hT) ∧
    ∀ (z : I → Plane) (u : Plane),
      amount P (legs D) T hT (fun i => z i + u) = amount P (legs D) T hT z :=
  on_layout hv P (legs D) T hT

#print axioms lemma_2_1

end
end Erdos366.Prices
