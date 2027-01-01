import BD78Payload
import BD78Transport

namespace Erdos366.DoubleGate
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B J : Sector} {V : Type} {v : V} {d : Fin 3 → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {y : ∀ i, P i → Board k (R i)} {z : ∀ i, P i → R i} {w : ∀ i, P i → F i}

/-- The two descriptions of the first gate are derived inside the joint
extension, and persist under any further attachment. -/
theorem first_readings (hb : B ≤ I) (t : ∀ i, R i) (q : ∀ i, R i →+* F i)
    (v : V) (hy : Follows Γ I B (fun i => panel k f i ∘ e i) y) :
    Follows Γ I B (fun i => fullChild k t f i ∘ e i)
        (fun i => collectR k (t i) ∘ y i) ∧
    ∀ j ≤ k, Follows Γ I B (fun i => fieldChild j q v f i ∘ e i)
        (fun i => collectF k (q i) (fun b => d b v) j ∘ y i) := by
  constructor
  · have he : (fun i => collectR k (t i) ∘ (panel k f i ∘ e i)) =
        (fun i => fullChild k t f i ∘ e i) := by
      funext i r
      exact first_ring k (t i) (fun n => f 0 n i (e i r 0)) (fun n => f 1 n i (e i r 1))
    rw [← he]
    exact via_map hb hy _
  · intro j hj
    have he : (fun i => collectF k (q i) (fun b => d b v) j ∘ (panel k f i ∘ e i)) =
        (fun i => fieldChild j q v f i ∘ e i) := by
      funext i r
      exact first_field (q i) (fun b => d b v)
        (fun n => f 0 n i (e i r 0)) (fun n => f 1 n i (e i r 1)) hj
    rw [← he]
    exact via_map hb hy _

end
end Erdos366.DoubleGate
