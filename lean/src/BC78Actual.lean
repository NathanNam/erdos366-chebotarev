import BC78Packet
import BC78Joint
import BC78Whole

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

/-- Generate the two readings, preserving them under further extensions.
Only the ring product and field coefficient are attached. The intermediate
products are handled by masks and need no attachments. -/
theorem realize_price (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (fork tag J)) (cap : Limits (fork tag J) c k K D ε ρ)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : LocalDigits f v)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    : ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Γ : Ctx T Q) (e : ∀ i, Q i → ∀ b, Words A (d b)) (b : Asymptotic u)
      (z : ∀ i, Q i → R i) (z' : ∀ i, Q i → F i),
      FreePath (warm T tag A d |s| s) Γ e b ∧
      Follows Γ I J (fun i => rawRing f t k i ∘ e i) z ∧
      Follows Γ I J (fun i => rawField f q k v i ∘ e i) z' ∧
      Covered Γ (bill h k K s) z z' ∧
      EqualPrice Γ (ticket T z (bill h k K s)) (ticket T z' (bill h k K s)) := by
  have rx := packet_floor T A ho d s (rawRing f t k)
  have ry := packet_floor T A ho d s (rawField f q k v)
  obtain ⟨Q,_,_,Δ,l,b,a,y,path,p,r⟩ := attach_both hc ho.1 rx ry
  refine ⟨Q,_,_,Δ,l,b,a,y,path,p,r,?_⟩
  have ax : Fragment (canonical Δ) I J (port Δ (fun i => rawRing f t k i ∘ l i)) (port Δ a) :=
    p.2 Δ.ext_refl
  have ay : Fragment (canonical Δ) I J (port Δ (fun i => rawField f q k v i ∘ l i)) (port Δ y) :=
    r.2 Δ.ext_refl
  rw [ring_port] at ax
  rw [field_port] at ay
  exact one_gate_price (extends_free path) hz hs ep eh ho cap hd hlen one sur md last zero ax ay

end
end Erdos366.GateExpansion
