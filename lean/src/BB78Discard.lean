import BB78Lift
import BB78Budget


namespace Erdos366.GateHeat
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
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift
open Erdos366.MatchCarry
variable {α β V : Type} {u : Ultrafilter α} {T : Series u} [Fintype β] [Fintype V]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}
    {B K x : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
  {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
  {l : β} {v : V} {c : β → ℝ} {n : β → ℕ} {δ : Type} {r : Tree β δ}
  {f : ∀ l i, Words k (d l) → G i} {e : ∀ i, P i → ∀ l, Words k (d l)}
  {m : δ → ∀ i, G i →+ G i →+ G i} {I : Sector} {z : ∀ i, P i → G i}
variable {j : ℕ} {Z h ε ρ : ℝ}

theorem word_leaves (ext : (warm T tag k d |x| x).Ext Γ e) (hx : 0 ≤ x)
    (hc : ∀ i, 0 < c i) (hk : 0 < K) (hb : K ≤ B)
    (hd : ∀ i u, (d i u:ℝ) ≤ B) (hlen : ∀ l, (d l v:ℝ) = c l*K)
    (one : Lifts f v n) (lab : labels tag r) :
    Leaves (fun S i => (canonical Γ).Has
      (Probe.tap (up (temperatures c n x K B i)) : Probe T S G) (port Γ (feed f e i))) r := by
  induction r with
  | leaf J l =>
    obtain rfl := (show J = tag l from lab)
    exact word_tap ext hx (hc l) hk hb hd (hlen l) one
  | node _ _ _ _ il ir => exact ⟨il lab.1,ir lab.2⟩

/-- Discharge a previous carry premise from the actual leaves and a realized term.
The gradient threshold is used by discard_at when this supply is spent. -/
theorem discard_tree (ext : (warm T tag k d |x| x).Ext Γ e) (hx : 0 ≤ x)
    (hd : ∀ i u, (d i u:ℝ) ≤ B) (hlen : ∀ l, (d l v:ℝ) = c l*K)
    (one : Lifts f v n) (lab : labels tag r) (ho : Ordered I r)
    (cap : Budget r c n j K B ε ρ) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ev : Realizes (canonical Γ) I m (fun i => port Γ (feed f e i)) r (port Γ z)) :
    Discard Γ h (1-(j:ℝ)/K) Z x z := by
  have sit := situated_of_ordered ho
  have l := word_leaves ext hx cap.positive cap.length cap.bounded hd hlen one lab
  have a := (World.has_tap.mp (tree_heat sit l ev)).2
  obtain ⟨w,p,eq⟩ := (route_min sit (temperatures c n x K B)).1
  refine ⟨β,_,c,w,n,j,K,B,ε,ρ,within_budget sit p cap,rfl,ep,eh,?_⟩
  rw [← eq] at a
  unfold temperatures at a
  rw [route_translate p] at a
  exact reflect_tap.mp a

end
end Erdos366.GateHeat
