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
variable [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

theorem table_ready {X : α → Type} (T : Series u) (A : V → Type)
    [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    (ho : Situated I (branch tag B J)) (d : Fin 3 → V → ℕ) (s : ℝ)
    (x : ∀ i, (∀ b, Words A (d b)) → X i) :
    Floor (warm T tag A d |s| s) I x := by
  have ht : ∀ b, tag b ≤ I := by
    intro b
    fin_cases b
    · exact ho.2.2.1.2.2.1
    · exact ho.2.2.1.2.2.2
    · exact ho.2.2.2
  constructor
  · refine .of_forall fun i y y' he => ?_
    exact congrArg (x i) (funext fun b => funext fun v => funext fun n => he b v n (ht b))
  · unfold warm
    rw [Ctx.at_shift]
    have he : (0 : α → Plane) - (fun _ => up |s|) = fun _ => up (-|s|) := by
      funext i
      simp [up_neg]
    rw [he]
    exact (common_floor T tag A d (le_refl |s|)).map x

theorem input_taps (ext : (warm T tag A d |s| s).Ext Γ e) (hs : 0 ≤ s)
    (cap : Limits (branch tag B J) c k K D ε ρ)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : liftsAt d f v) : Taps (canonical Γ) tag c s K D (dataAt Γ e f) := by
  intro p b
  have h : Lifts (fun b => f b (slots p b)) v (slots p) := fun b => one b (slots p b)
  exact word_tap ext hs (cap.positive b) cap.length cap.bounded hd (hlen b) h

end
end Erdos366.DoubleGate
