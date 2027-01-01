import BD78Install
import BD78Price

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

/-- The two gates are evaluated together. The same child array produces
the intermediate ring reading and all of the intermediate field readings. -/
theorem double_gate_price (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (branch tag B J)) (cap : Limits (branch tag B J) c k K D ε ρ)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : liftsAt d f v)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i r, q i r = 0 ↔ t i ∣ r)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    : ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (e : ∀ i, Q i → ∀ b, Words A (d b)) (b : Asymptotic u)
      (y : ∀ i, Q i → Board k (R i)) (z : ∀ i, Q i → R i) (w : ∀ i, Q i → F i),
      FreePath (warm T tag A d |s| s) Δ e b ∧ Installed Δ I B J e k f v t q y z w ∧
      Follows Δ I B (fun i => fullChild k t f i ∘ e i)
        (fun i => collectR k (t i) ∘ y i) ∧
      (∀ j ≤ k, Follows Δ I B (fun i => fieldChild j q v f i ∘ e i)
        (fun i => collectF k (q i) (fun b => d b v) j ∘ y i)) ∧
      Covered Δ (GateExpansion.bill h k K s) z w ∧
      EqualPrice Δ (ticket T z (GateExpansion.bill h k K s))
        (ticket T w (GateExpansion.bill h k K s)) := by
  obtain ⟨Q,_,_,Δ,e,b,y,z,w,p,r⟩ := install hc ho (warm T tag A d |s| s).ext_refl k f v t q
  have hr := first_readings ho.2.2.1.1 t q v r.1
  exact ⟨Q,_,_,Δ,e,b,y,z,w,p,r,hr.1,hr.2,two_prices (extends_free p)
    hz hs ep eh ho cap hd hlen one sur md last zero r.1 r.2.1 r.2.2⟩

end
end Erdos366.DoubleGate
