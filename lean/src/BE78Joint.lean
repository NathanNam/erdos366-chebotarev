import BE78Family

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


/-- Build joint witnesses before comparing the sequential prices. -/
theorem joint_prices (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ho : ∀ a, Situated I (r a)) (lab : ∀ a, labels tag (r a))
    (l : List κ)
    (ep : ∀ a, ε a ≤ ρ a) (eh : ∀ a, h ≤ (ρ a-ε a)*Z)
    (cap : ∀ a, Limits (r a) (c a) (k a) (K a) (D a) (ε a) (ρ a))
    (hd : ∀ a b u, (d b u:ℝ) ≤ D a) (hlen : ∀ a b, (d b (v a):ℝ) = c a b*K a)
    (one : ∀ a, localLift (f a) (v a))
    (sur : ∀ a i, Function.Surjective (q a i))
    (md : ∀ a i r, q a i r = 0 ↔ t a i ∣ r)
    (last : ∀ a i, t a i ^ k a ≠ 0) (zero : ∀ a i, t a i ^ (k a+1) = 0)
    : ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (e : ∀ i, Q i → ∀ b, Words A (d b)) (b : Asymptotic u)
      (z : ∀ a i, Q i → R a i) (w : ∀ a, ℕ → Signal Q (F a)),
      FreePath (warm T tag A d |s| s) Δ e b ∧
      (∀ a ∈ l, Reads Δ I (k a) (fun b => d b (v a)) (t a) (q a)
        (feedDigits (f a) e) (r a) (z a) (w a) ∧
        Covered Δ (GateExpansion.bill h (k a) (K a) s) (z a) (w a (k a))) ∧
      sequential (asks T z l (fun a => GateExpansion.bill h (k a) (K a) s)) Δ (fun _ => id) =
      sequential (asks T (fun a => w a (k a)) l
        (fun a => GateExpansion.bill h (k a) (K a) s)) Δ (fun _ => id) := by
  obtain ⟨Q,_,_,Δ,e,b,p,u⟩ := install_family T hc ho lab s l k f v
  choose y hy using u
  let L := fun a => layout (k a) (fun b => d b (v a)) (r a)
  let z := fun a => projected (L a) (t a) (y a)
  let w := fun a => residues (L a) (q a) (y a)
  have cost : ∀ a ∈ l, Covered Δ (GateExpansion.bill h (k a) (K a) s) (z a) (w a (k a)) := by
    intro a ha
    exact pay (extends_free p) hz hs (ep a) (eh a) (ho a) (lab a) (cap a) (hd a)
      (hlen a) (one a) (sur a) (md a) (last a) (zero a) (hy a ha)
  exact ⟨Q,_,_,Δ,e,b,z,w,p,fun a ha => ⟨recover (ho a) (t a) (q a) (hy a ha),cost a ha⟩,
    list_price (a := fun a => GateExpansion.bill h (k a) (K a) s)
      (y := fun a => w a (k a)) cost⟩

end
end Erdos366.ForestGate
