import BC78Endpoint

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
    {R : α → Type} [∀ i, CommRing (R i)]
    {t : ∀ i, R i} {k : ℕ} {L M : List ℕ}
variable {A : V → Type}
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
variable {F : α → Type} [∀ i, Field (F i)]
    {q : ∀ i, R i →+* F i} {z : ∀ i, P i → R i} {z' : ∀ i, P i → F i}

def rawRing (f : ∀ b : Bool, ℕ → ∀ i, Words A (d b) → R i) (t : ∀ i, R i) (k : ℕ)
    (i : α) (y : ∀ b, Words A (d b)) : R i :=
  ((List.range (k+1)).map fun a => t i ^ a * f false a i (y false)).sum *
  ((List.range (k+1)).map fun a => t i ^ a * f true a i (y true)).sum

def rawField (f : ∀ b : Bool, ℕ → ∀ i, Words A (d b) → R i) (q : ∀ i, R i →+* F i)
    (k : ℕ) (v : V) (i : α) (y : ∀ b, Words A (d b)) : F i :=
  ((diagonal (d false v) (d true v) k).map fun p =>
     q i (f false p.1 i (y false)) * q i (f true p.2 i (y true))).sum

theorem ring_port (Γ : Ctx T P) (e : ∀ i, P i → ∀ b : Bool, Words A (d b))
    (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i) (t : ∀ i, R i) (k : ℕ) :
    port Γ (fun i => rawRing f t k i ∘ e i) =
      digits (canonical Γ) t (List.range (k+1)) (portsOf Γ e f false) *
      digits (canonical Γ) t (List.range (k+1)) (portsOf Γ e f true) := by
  funext i z
  unfold digits
  rw [Pi.mul_apply,Pi.mul_apply,val_sum,val_sum]
  rfl

theorem field_port (Γ : Ctx T P) (e : ∀ i, P i → ∀ b : Bool, Words A (d b))
    (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i) (q : ∀ i, R i →+* F i) (k : ℕ) (v : V) :
    port Γ (fun i => rawField f q k v i ∘ e i) =
      convolution (canonical Γ) q (portsOf Γ e f false) (portsOf Γ e f true)
        (keepTerms degree (independentChoice d v slot) k
          (pairs (List.range (k+1)) (List.range (k+1)))) := by
  rw [diagonal_eq]
  funext i z
  unfold convolution
  rw [val_sum]
  rfl

end
end Erdos366.GateExpansion
