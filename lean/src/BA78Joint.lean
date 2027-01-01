import AZ78Endpoint


namespace Erdos366.MatchCarry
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {β δ : Type} {I : Sector} {r : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i}
variable {x y : ∀ i, P i → G i} {J : Sector} {z : β → ∀ i, P i → G i}
    {j : ∀ i, Q i → P i}
variable {δ' : Type} {G' : α → Type} [∀ i, Finite (G' i)] [∀ i, AddCommGroup (G' i)]
    {m' : δ' → ∀ i, G' i →+ G' i →+ G' i} {r' : Tree β δ'} {z' : β → ∀ i, P i → G' i}
    {b : Asymptotic u} {v : ∀ i, Q i → G i} {w : ∀ i, Q i → G' i}

def Together (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (r : Tree β δ)
    (m' : δ' → ∀ i, G' i →+ G' i →+ G' i) (z' : β → ∀ i, P i → G' i) (r' : Tree β δ')
    (Λ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u)
    (v : ∀ i, Q i → G i) (w : ∀ i, Q i → G' i) :=
  FreePath Γ Λ j b ∧ Stable Λ I m (pull z j) r v ∧ Stable Λ I m' (pull z' j) r' w

theorem joint_exists {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop)
    (ho : Ordered I r) (ho' : Ordered I r') (hz : Stocks Γ z r) (hz' : Stocks Γ z' r')
    (m : δ → ∀ i, G i →+ G i →+ G i) (m' : δ' → ∀ i, G' i →+ G' i →+ G' i) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Λ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u)
      (v : ∀ i, Q i → G i) (w : ∀ i, Q i → G' i),
      Together Γ I m z r m' z' r' Λ j b v w := by
  obtain ⟨Q,_,_,Δ,j,b,x,p,hx⟩ := evaluate hd ho hz m
  obtain ⟨D,_,_,Ξ,l,c,y,q,hy⟩ :=
    evaluate hd ho' (stocks_pull (t := r') (z := z') hz' (extends_free p)) m'
  exact ⟨D,_,_,Ξ,fun i => j i ∘ l i,b+c,fun i => x i ∘ l i,y,
    TapPrice.compose p q, stable_pull hx (extends_free q),hy⟩

end
end Erdos366.MatchCarry
