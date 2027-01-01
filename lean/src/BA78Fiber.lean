import AZ78Endpoint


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
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {H : α → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    {x : ∀ i, P i → G i} {y : ∀ i, P i → H i} {a : ℝ}

/-- Injective postprocessing preserves a tap, even after arbitrary other attachments. -/
theorem embedded_price (e : ∀ i, H i → G i) (he : ∀ i, Function.Injective (e i)) :
    EqualPrice Γ (ticket T (fun i => e i ∘ y i) a) (ticket T y a) := by
  intro Q _ _ Λ j _
  change Λ.inc (Raw.tap (fun _ => up a)) (fun i => (e i ∘ y i) ∘ j i) =
    Λ.inc (Raw.tap (fun _ => up a)) (fun i => y i ∘ j i)
  rw [Ctx.inc_tap,Ctx.inc_tap]
  have eq : (fun i => Body.tap (T.lab i) (up a) ((e i ∘ y i) ∘ j i)) =
      (fun i => Body.tap (T.lab i) (up a) (y i ∘ j i)) := by
    funext i
    exact le_antisymm (Body.tap_mono _ _ (fun _ _ w => congrArg (e i) w))
      (Body.tap_mono _ _ (fun _ _ w => he i w))
  rw [eq]

def Covered (Γ : Ctx T P) (a : ℝ) (x : ∀ i, P i → G i) (y : ∀ i, P i → H i) :=
  ∃ e : ∀ i, H i → G i, (∀ i, Function.Injective (e i)) ∧
    Γ.At (fun _ => up a) (x - fun i => e i ∘ y i)

theorem equal_after_correction (h : Covered Γ a x y) :
    EqualPrice Γ (ticket T x a) (ticket T y a) := by
  obtain ⟨e,he,hx⟩ := h
  intro Q _ _ Λ j w
  exact (difference (Ctx.supplies_tap.mpr hx) w).trans
    (embedded_price (y := y) (a := a) e he w)

end
end Erdos366.MatchCarry
