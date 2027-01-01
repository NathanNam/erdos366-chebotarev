import BC78Diagonal
import BC78Price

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
variable {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {q : ∀ i, R i →+* F i} {z : ∀ i, P i → R i} {z' : ∀ i, P i → F i}

def projected (_Γ : Ctx T P) (v : ℕ × ℕ → ∀ i, P i → F i) (U : List (ℕ × ℕ)) :
    ∀ i, P i → F i := fun i p => (U.map fun a => v a i p).sum

omit [∀ i, Finite (F i)] in
theorem port_sum (Γ : Ctx T P) (v : ℕ × ℕ → ∀ i, P i → F i) (U : List (ℕ × ℕ)) :
    port Γ (projected Γ v U) = (U.map fun a => port Γ (v a)).sum := by
  funext i p
  rw [val_sum]
  rfl

/-- Two length-(k+1) lists including higher lifts. The field side uses only
independent positions (a,k-a), with zero contribution from the empty list. -/
theorem diagonal_price
    (ext : (warm T tag A d |s| s).Ext Γ e)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (fork tag J)) (cap : Limits (fork tag J) c k K D ε ρ)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : LocalDigits f v)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (whole : Fragment (canonical Γ) I J
      (digits (canonical Γ) t (List.range (k+1)) (portsOf Γ e f false) *
       digits (canonical Γ) t (List.range (k+1)) (portsOf Γ e f true)) (port Γ z))
    (g : ℕ × ℕ → ∀ i, P i → F i)
    (parts : ∀ p ∈ diagonal (d false v) (d true v) k, Fragment (canonical Γ) I J
      ((send (canonical Γ) (fun i => (q i).toAddMonoidHom) (portsOf Γ e f false p.1)) *
       (send (canonical Γ) (fun i => (q i).toAddMonoidHom) (portsOf Γ e f true p.2)))
      (port Γ (g p))) :
    EqualPrice Γ (ticket T z (bill h k K s))
      (ticket T (projected Γ g (diagonal (d false v) (d true v) k)) (bill h k K s)) := by
  refine (one_gate_price (z' := projected Γ g (diagonal (d false v) (d true v) k))
    ext hz hs ep eh ho cap hd hlen one sur md last zero whole ?_).2
  rw [diagonal_eq,port_sum]
  exact field_coefficient ho.1 q _ _ _ _ parts

end
end Erdos366.GateExpansion
