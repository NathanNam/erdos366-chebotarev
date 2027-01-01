import BA78List
import BA78Joint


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
variable {κ : Type} {F F' : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    [∀ j i, Finite (F' j i)] [∀ j i, AddCommGroup (F' j i)]
    {q : List κ} {a : κ → ℝ}
variable {π : ∀ j i, G i →+ F j i} {π' : ∀ j i, G' i →+ F' j i}
    {p : Asymptotic u} {h : ℝ} {ha : ∀ j, a j ≤ h}

theorem reads_match (ho : Ordered I r) (hz : Stocks Γ z r)
    (both : Together Γ I m z r m' z' r' Λ j b v w)
    (cover : ∀ l ∈ q, Covered Λ (a l) (fun i => π l i ∘ v i) (fun i => π' l i ∘ w i))
    (first : Reads Γ I m z r π q a ha p) :
    Reads Γ I m' z' r' π' q a ha p := by
  obtain ⟨path,root,root'⟩ := both
  have eq := read_eq ho hz first path root
  have atField := list_price (x := fun l i => π l i ∘ v i) (y := fun l i => π' l i ∘ w i)
    (a := a) cover
  refine ⟨Q,_,_,Λ,j,b,w,path,root',?_⟩
  rw [← eq,atField]
  simp only [menu,Erdos366.DigitMotion.targets,joint,asks,List.map_map,Function.comp_def,sendRequest,point,tapTest,ticket]

end
end Erdos366.MatchCarry
