import BB78Off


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
variable {δ C : Type} {r : Tree β δ} {c : β → ℝ} {v : V}
    {n : C → β → ℕ} {j : ℕ} {ε ρ : ℝ} {L : List C}

variable {R F : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, Field (F i)]
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {I : Sector} {e : ∀ i, P i → ∀ l, Words k (d l)} {h Z : ℝ}

/-- Sufficient inputs after the arithmetic expansion. No temperature or price
of an omitted term is assumed. All terms use one context over the same digits. -/
theorem pieces_of_runs (ext : (warm T tag k d |x| x).Ext Γ e) (hx : 0 ≤ x)
    (hd : ∀ i u, (d i u:ℝ) ≤ B) (hlen : ∀ l, (d l v:ℝ) = c l*K)
    (lab : labels tag r) (ho : Ordered I r) (cap : Limits r c j K B ε ρ)
    (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (q : ∀ i, R i →+* F i) (surj : ∀ i, Function.Surjective (q i))
    (t : ∀ i, R i) (mod_t : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ j ≠ 0) (zero : ∀ i, t i ^ (j+1) = 0)
    (n : C → β → ℕ) (L : List C) (u : C → ∀ i, P i → R i)
    {A : ∀ i, P i → R i} {D : ∀ i, P i → F i}
    (prod : ∀ i p, A i p = (L.map fun a => t i ^ indexSum n a * u a i p).sum)
    (coeff : ∀ i p, D i p =
      ((keepTerms (indexSum n) (independentChoice d v n) j L).map fun a => q i (u a i p)).sum)
    (runs : ∀ a ∈ offTerms (indexSum n) (independentChoice d v n) j L,
      ∃ (f : ∀ l i, Words k (d l) → R i) (m : δ → ∀ i, R i →+ R i →+ R i),
        Lifts f v (n a) ∧ Realizes (canonical Γ) I m (fun i => port Γ (feed f e i)) r
          (port Γ (fun i p => t i ^ indexSum n a * u a i p))) :
    Pieces Γ h (1-(j:ℝ)/K) Z x A D := by
  refine expanded_pieces q surj t j mod_t last zero (indexSum n)
    (independentChoice d v n) L u prod coeff ?_
  intro a ha
  obtain ⟨f,m,lift,ev⟩ := runs a ha
  exact discard_tree ext hx hd hlen lift lab ho (off_budget cap hlen ha) ep eh ev

end
end Erdos366.GateHeat
