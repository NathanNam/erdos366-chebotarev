import BC78Supply
import BC78Transfer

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
variable {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {q : ∀ i, R i →+* F i} {z : W.Val R} {z' : W.Val F}

theorem at_gate {x : Bool → ℕ → W.Val R}
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (fork tag J)) (cap : Limits (fork tag J) c k K D ε ρ)
    (hlen : ∀ i, (d i v:ℝ) = c i*K) (hx : SuppliedDigits W tag c s K D x)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (whole : Fragment W I J (digits W t L (x false) * digits W t M (x true)) z)
    (field : Fragment W I J (convolution W q (x false) (x true)
      (keepTerms degree (independentChoice d v slot) k (pairs L M))) z') :
    W.At (up (bill h k K s)) (z - send W (injectTop q t k sur md last zero) z') :=
  masked_transfer ho.1 sur md last zero whole field fun _ a =>
    supplied_off hz hs ep eh ho cap hlen hx t a

end
end Erdos366.GateExpansion
