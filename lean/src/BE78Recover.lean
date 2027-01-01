import BE78Read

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
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}

theorem recover {m : β → ℕ} {x : Source β P R} {y : Sheet P R (layout k m r)}
    (ho : Situated I r) (t : ∀ i, R i) (q : ∀ i, R i →+* F i)
    (a : Built Γ I k m x r y) :
    Reads Γ I k m t q x r (projected (layout k m r) t y) (residues (layout k m r) q y) := by
  induction r with
  | leaf B b =>
    change y = table k m x b at a
    subst y
    refine ⟨rfl,fun n hn => ?_⟩
    funext i u
    exact leaf_field m b (q i) (fun j => x b j i u) n hn
  | node J g l r il ir =>
    obtain ⟨x₁,x₂,h₁,h₂,hf⟩ := a
    let L := layout k m l
    let M := layout k m r
    refine ⟨_,_,_,_,il ho.2.2.1 h₁,ir ho.2.2.2 h₂,?_,fun n _ => ?_⟩
    · have a := DoubleGate.via_map ho.1 hf (fun i => ringMap (merge L M) (t i))
      have eq : (fun i => ringMap (merge L M) (t i) ∘ pairUp L M x₁ x₂ i) =
          multiply (projected L t x₁) (projected M t x₂) := by
        funext i p
        exact ring_join L M (t i) (x₁ i p) (x₂ i p)
      rw [eq] at a
      exact a
    · have a := DoubleGate.via_map ho.1 hf (fun i => fieldMap (merge L M) (q i) n)
      have eq : (fun i => fieldMap (merge L M) (q i) n ∘ pairUp L M x₁ x₂ i) =
          coeff (residues L q x₁) (residues M q x₂) n := by
        funext i p
        exact field_join L M (q i) (x₁ i p) (x₂ i p) n
      rw [eq] at a
      exact a

end
end Erdos366.ForestGate
