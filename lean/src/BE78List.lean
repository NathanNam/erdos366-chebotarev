import BE78Arbitrary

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
variable {α β δ κ : Type} {u : Ultrafilter α} {T : Series u}
    {I : Sector} {r : κ → Tree β δ} [Fintype β] {V : Type} [Fintype V] {A : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    {v : κ → V} {d : β → V → ℕ}
    {k : κ → ℕ} {K D ε ρ : κ → ℝ} {h Z s : ℝ} {c : κ → β → ℝ} {tag : β → Sector}
    {R : κ → α → Type} [∀ a i, CommRing (R a i)] [∀ a i, Finite (R a i)]
    {F : κ → α → Type} [∀ a i, Field (F a i)] [∀ a i, Finite (F a i)]
    {t : ∀ a i, R a i} {q : ∀ a i, R a i →+* F a i}
    {f : ∀ a b, ℕ → ∀ i, Words A (d b) → R a i}


variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
  {e : ∀ i, P i → ∀ b, Words A (d b)} {z : ∀ a i, P i → R a i}
  {w : ∀ a, ℕ → Signal P (F a)}

/-- Compare arbitrary persistent outputs jointly, in their specified order,
after any further extension. The trees themselves can vary by request. -/
theorem arbitrary_list {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (ext : (warm T tag A d |s| s).Ext Γ e)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ho : ∀ a, Situated I (r a)) (lab : ∀ a, labels tag (r a))
    (l : List κ)
    (ep : ∀ a, ε a ≤ ρ a) (eh : ∀ a, h ≤ (ρ a-ε a)*Z)
    (cap : ∀ a, Limits (r a) (c a) (k a) (K a) (D a) (ε a) (ρ a))
    (hd : ∀ a b u, (d b u:ℝ) ≤ D a) (hlen : ∀ a b, (d b (v a):ℝ) = c a b*K a)
    (one : ∀ a, localLift (f a) (v a))
    (sur : ∀ a i, Function.Surjective (q a i))
    (md : ∀ a i r, q a i r = 0 ↔ t a i ∣ r)
    (last : ∀ a i, t a i ^ k a ≠ 0) (zero : ∀ a i, t a i ^ (k a+1) = 0)
    (ev : ∀ a ∈ l, Reads Γ I (k a) (fun b => d b (v a)) (t a) (q a)
      (feedDigits (f a) e) (r a) (z a) (w a))
    {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i} (ex : Γ.Ext Δ j) :
    sequential (asks T z l (fun a => GateExpansion.bill h (k a) (K a) s)) Δ j =
    sequential (asks T (fun a => w a (k a)) l (fun a => GateExpansion.bill h (k a) (K a) s)) Δ j := by
  refine joint_price ?_ ex
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (arbitrary_readings hc ext hz hs (ep a) (eh a) (ho a) (lab a) (cap a) (hd a)
      (hlen a) (one a) (sur a) (md a) (last a) (zero a) (ev a List.mem_cons_self))
      (ih fun m hm => ev m (List.mem_cons_of_mem _ hm))

end
end Erdos366.ForestGate
