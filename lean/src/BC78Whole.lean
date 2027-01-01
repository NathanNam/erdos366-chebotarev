import BC78Digits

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

/-- Every function of the two digit tables is available at zero within
the common ambient sector. No information about the middle sector is asserted. -/
theorem packet_floor {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (T : Series u) (A : V → Type) [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    (ho : Situated I (fork tag J)) (d : Bool → V → ℕ) (s : ℝ)
    (x : ∀ i, (∀ b, Words A (d b)) → G i) :
    Floor (warm T tag A d |s| s) I x := by
  have h : ∀ b, tag b ≤ I := by
    intro b
    cases b
    · exact ho.2.2.1
    · exact ho.2.2.2
  constructor
  · refine .of_forall fun i y y' e => ?_
    exact congrArg (x i) (funext fun b => funext fun v => funext fun n => e b v n (h b))
  · unfold warm
    rw [Ctx.at_shift]
    have he : (0 : α → Plane) - (fun _ => up |s|) = fun _ => up (-|s|) := by
      funext i
      simp [up_neg]
    rw [he]
    exact (common_floor T tag A d (le_refl |s|)).map x

end
end Erdos366.GateExpansion
