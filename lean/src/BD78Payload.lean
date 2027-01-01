import BD78Child
import BD78Heat
import BD78Expand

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

def liftsAt (d : Fin 3 → V → ℕ)
    (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i) (v : V) :=
  ∀ b n, ∀ j : n < d b v, ∃ g : ∀ i, A v → R i, ∀ i y, f b n i y = g i (y v ⟨n,j⟩)

def dataAt (Γ : Ctx T P) (e : ∀ i, P i → ∀ b : Fin 3, Words A (d b))
    (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i) (b : Fin 3) (n : ℕ) :
    (canonical Γ).Val R := port Γ (fun i p => f b n i (e i p b))

def panel (k : ℕ) (f : ∀ b : Fin 3, ℕ → ∀ i, Words A (d b) → R i)
    (i : α) (r : ∀ b, Words A (d b)) : Board k (R i) :=
  outer k (fun n => f 0 n i (r 0)) (fun n => f 1 n i (r 1))

def fullChild (k : ℕ) (t : ∀ i, R i) (f : ∀ b : Fin 3, ℕ → ∀ i, Words A (d b) → R i)
    (i : α) (r : ∀ b, Words A (d b)) :=
  word k (t i) (fun n => f 0 n i (r 0)) * word k (t i) (fun n => f 1 n i (r 1))

def fieldChild (j : ℕ) (q : ∀ i, R i →+* F i) (v : V)
    (f : ∀ b : Fin 3, ℕ → ∀ i, Words A (d b) → R i)
    (i : α) (r : ∀ b, Words A (d b)) :=
  ((diagonal (d 0 v) (d 1 v) j).map fun p =>
    q i (f 0 p.1 i (r 0)) * q i (f 1 p.2 i (r 1))).sum

def outR (k : ℕ) (t : ∀ i, R i) (f : ∀ b : Fin 3, ℕ → ∀ i, Words A (d b) → R i)
    (e : ∀ i, P i → ∀ b, Words A (d b)) (y : ∀ i, P i → Board k (R i)) (i : α) (p : P i) :=
  rootR k (t i) (y i p) (fun n => f 2 n i (e i p 2))

def outF (k : ℕ) (q : ∀ i, R i →+* F i) (v : V)
    (f : ∀ b : Fin 3, ℕ → ∀ i, Words A (d b) → R i)
    (e : ∀ i, P i → ∀ b, Words A (d b)) (y : ∀ i, P i → Board k (R i)) (i : α) (p : P i) :=
  rootF k (q i) (fun b => d b v) (y i p) (fun n => f 2 n i (e i p 2))

end
end Erdos366.DoubleGate
