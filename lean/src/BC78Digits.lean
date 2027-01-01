import BC78Supply

namespace Erdos366.GateExpansion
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
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}
variable {V : Type} {d : Bool → V → ℕ} {v : V} {tag : Bool → Sector} {c : Bool → ℝ}
    {K D ε ρ h Z s : ℝ} {p : ℕ × ℕ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {t : ∀ i, R i} {k : ℕ} {L M : List ℕ}
variable [Fintype V] {A : V → Type} [∀ a, Fintype (A a)] [∀ a, Nonempty (A a)]
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}

/-- Below the length at v use only the selected slot. Above it the
function may depend on every place of the same input. -/
def LocalDigits (f : ∀ b : Bool, ℕ → ∀ i, Words A (d b) → R i) (v : V) :=
  ∀ b n, ∀ j : n < d b v, ∃ g : ∀ i, A v → R i,
    ∀ i y, f b n i y = g i (y v ⟨n,j⟩)

def portsOf (Γ : Ctx T P) (e : ∀ i, P i → ∀ b : Bool, Words A (d b))
    (f : ∀ b : Bool, ℕ → ∀ i, Words A (d b) → R i) (b : Bool) (n : ℕ) :
    (canonical Γ).Val R := port Γ (fun i p => f b n i (e i p b))

theorem digits_supplied (ext : (warm T tag A d |s| s).Ext Γ e) (hs : 0 ≤ s)
    (cap : Limits (fork tag J) c k K D ε ρ) (hd : ∀ b u, (d b u:ℝ) ≤ D)
    (hlen : ∀ b, (d b v:ℝ) = c b*K) (one : LocalDigits f v) :
    SuppliedDigits (canonical Γ) tag c s K D (portsOf Γ e f) := by
  intro p l
  let g := fun b => f b (slot p b)
  have h : Lifts g v (slot p) := fun b => one b (slot p b)
  exact word_tap ext hs (cap.positive l) cap.length cap.bounded hd (hlen l) h

end
end Erdos366.GateExpansion
