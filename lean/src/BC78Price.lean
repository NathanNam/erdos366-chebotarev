import BC78Digits
import BC78Available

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

/-- An equality of request prices in all further extensions for one
multiplication of two lists. Neither expansion nor a discarded tap is assumed. -/
theorem one_gate_price
    (ext : (warm T tag A d |s| s).Ext Γ e)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (fork tag J)) (cap : Limits (fork tag J) c k K D ε ρ)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : LocalDigits f v)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (whole : Fragment (canonical Γ) I J
      (digits (canonical Γ) t L (portsOf Γ e f false) *
       digits (canonical Γ) t M (portsOf Γ e f true)) (port Γ z))
    (field : Fragment (canonical Γ) I J
      (convolution (canonical Γ) q (portsOf Γ e f false) (portsOf Γ e f true)
       (keepTerms degree (independentChoice d v slot) k (pairs L M))) (port Γ z')) :
    Covered Γ (bill h k K s) z z' ∧
    EqualPrice Γ (ticket T z (bill h k K s)) (ticket T z' (bill h k K s)) := by
  have hx := digits_supplied ext (hz.trans hs) cap hd hlen one
  have he := at_gate hz hs ep eh ho cap hlen hx sur md last zero whole field
  have cover : Covered Γ (bill h k K s) z z' := by
    refine ⟨fun i => injectTop q t k sur md last zero i,injective_top sur md last zero,?_⟩
    apply reflect_tap.mp
    exact he
  exact ⟨cover,equal_after_correction cover⟩

end
end Erdos366.GateExpansion
