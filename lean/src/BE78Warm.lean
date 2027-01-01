import BE78Blocks

namespace Erdos366.ForestGate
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
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}
variable [Fintype β] [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

def feedDigits (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i)
    (e : ∀ i, P i → ∀ b, Words A (d b)) : Source β P R :=
  fun b n i r => f b n i (e i r b)

def localLift (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i) (v : V) :=
  ∀ b n, ∀ j : n < d b v, ∃ g : ∀ i, A v → R i, ∀ i y, f b n i y = g i (y v ⟨n,j⟩)

theorem initial {X : α → Type} (ext : (warm T tag A d |s| s).Ext Γ e) (b : β)
    (g : ∀ i, Words A (d b) → X i) :
    Floor Γ (tag b) (fun i p => g i (e i p b)) := by
  let w := fun i (p : ∀ b, Words A (d b)) => g i (p b)
  suffices Floor (warm T tag A d |s| s) (tag b) w from floor_pull (x := w) (j := e) this ext
  constructor
  · refine .of_forall fun i y y' he => ?_
    exact congrArg (g i) (funext fun a => funext fun n => he b a n le_rfl)
  · unfold warm
    rw [Ctx.at_shift]
    have he : (0 : α → Plane) - (fun _ => up |s|) = fun _ => up (-|s|) := by
      funext i
      simp [up_neg]
    rw [he]
    exact (common_floor T tag A d (le_refl |s|)).map w

omit [∀ i, CommRing (R i)] [∀ i, Finite (R i)] in
theorem starts (ext : (warm T tag A d |s| s).Ext Γ e) (b : β) (k : ℕ) (m : β → ℕ)
    (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i) :
    Floor Γ (tag b) (table k m (feedDigits f e) b) :=
  initial ext b (fun i a (n : Fin (k+1)) => f b n.val i a)

end
end Erdos366.ForestGate
