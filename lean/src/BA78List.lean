import BA78Fiber


namespace Erdos366.MatchCarry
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
open Erdos366.GuardShift

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {κ : Type} {F F' : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    [∀ j i, Finite (F' j i)] [∀ j i, AddCommGroup (F' j i)]
    {q : List κ} {a : κ → ℝ}

variable {x : ∀ j i, Q i → F j i} {y : ∀ j i, Q i → F' j i}

theorem pointwise_price (h : ∀ j ∈ q, Covered Λ (a j) (x j) (y j)) :
    List.Forall₂ (EqualPrice Λ) (asks T x q a) (asks T y q a) := by
  induction q with
  | nil => exact .nil
  | cons j q ih =>
    exact .cons (equal_after_correction (h j List.mem_cons_self))
      (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem list_price (h : ∀ j ∈ q, Covered Λ (a j) (x j) (y j)) :
    sequential (asks T x q a) Λ (fun _ => id) =
    sequential (asks T y q a) Λ (fun _ => id) :=
  joint_price (pointwise_price h) Λ.ext_refl

end
end Erdos366.MatchCarry
