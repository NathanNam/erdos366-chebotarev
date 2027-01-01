import BD78Family
import BD78Result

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
variable {α κ : Type} {u : Ultrafilter α} {T : Series u}
    {I B J : Sector} {V : Type} [Fintype V] {A : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    {v : κ → V} {d : Fin 3 → V → ℕ}
    {k : κ → ℕ} {K D ε ρ : κ → ℝ} {h Z s : ℝ} {c : κ → Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : κ → α → Type} [∀ a i, CommRing (R a i)] [∀ a i, Finite (R a i)]
    {F : κ → α → Type} [∀ a i, Field (F a i)] [∀ a i, Finite (F a i)]
    {t : ∀ a i, R a i} {q : ∀ a i, R a i →+* F a i}
    {f : ∀ a b, ℕ → ∀ i, Words A (d b) → R a i}

/-- A single free path for any finite ordered family. Places, rings, lifts,
positions and bounds may vary with the label. -/
theorem joint_prices (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ho : Situated I (branch tag B J)) (l : List κ)
    (ep : ∀ a, ε a ≤ ρ a) (eh : ∀ a, h ≤ (ρ a-ε a)*Z)
    (cap : ∀ a, Limits (branch tag B J) (c a) (k a) (K a) (D a) (ε a) (ρ a))
    (hd : ∀ a b u, (d b u:ℝ) ≤ D a) (hlen : ∀ a b, (d b (v a):ℝ) = c a b*K a)
    (one : ∀ a, liftsAt d (f a) (v a))
    (sur : ∀ a i, Function.Surjective (q a i))
    (md : ∀ a i r, q a i r = 0 ↔ t a i ∣ r)
    (last : ∀ a i, t a i ^ k a ≠ 0) (zero : ∀ a i, t a i ^ (k a+1) = 0) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (e : ∀ i, Q i → ∀ b, Words A (d b)) (b : Asymptotic u)
      (y : ∀ a i, Q i → Board (k a) (R a i)) (z : ∀ a i, Q i → R a i)
      (w : ∀ a i, Q i → F a i),
      FreePath (warm T tag A d |s| s) Δ e b ∧
      (∀ a ∈ l, Installed Δ I B J e (k a) (f a) (v a) (t a) (q a) (y a) (z a) (w a) ∧
        Covered Δ (GateExpansion.bill h (k a) (K a) s) (z a) (w a)) ∧
      sequential (asks T z l (fun a => GateExpansion.bill h (k a) (K a) s)) Δ (fun _ => id) =
      sequential (asks T w l (fun a => GateExpansion.bill h (k a) (K a) s)) Δ (fun _ => id) := by
  obtain ⟨Q,_,_,Δ,e,b,p,r⟩ := install_family T hc ho s l k f v t q
  choose y z w hw using r
  have cost : ∀ a ∈ l, Covered Δ (GateExpansion.bill h (k a) (K a) s) (z a) (w a) := by
    intro a ha
    obtain ⟨hr,hs₁,hs₂⟩ := hw a ha
    exact (two_prices (extends_free p) hz hs (ep a) (eh a) ho (cap a) (hd a)
      (hlen a) (one a) (sur a) (md a) (last a) (zero a) hr hs₁ hs₂).1
  exact ⟨Q,_,_,Δ,e,b,y,z,w,p,fun a ha => ⟨hw a ha,cost a ha⟩,
    list_price (a := fun a => GateExpansion.bill h (k a) (K a) s) cost⟩

end
end Erdos366.DoubleGate
