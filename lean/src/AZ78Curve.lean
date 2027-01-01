import AZ78Quote


namespace Erdos366.GuardShift
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem nonneg_list (qs : List (Request T P)) (Λ : Ctx T Q) (j : ∀ i, Q i → P i) :
    0 ≤ sequential qs Λ j := by
  induction qs generalizing Q with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [sequential]
    exact add_nonneg (Ctx.inc_nonneg Λ a.probe (fun i => a.port i ∘ j i)) (ih _ _)

/-- The graph has one nonnegative value at every real gradient.
Convexity is stated directly in the ordered space of asymptotic prices. -/
def Curve (f : ℝ → Asymptotic u → Prop) :=
  (∀ x, ∃! p, f x p) ∧
  (∀ x p, f x p → 0 ≤ p) ∧
  ∀ {x y t : ℝ} {p q r : Asymptotic u}, t ∈ Set.Icc (0:ℝ) 1 →
    f x p → f y q → f ((1-t)*x+t*y) r → r ≤ (1-t) • p + t • q

end
end Erdos366.GuardShift
