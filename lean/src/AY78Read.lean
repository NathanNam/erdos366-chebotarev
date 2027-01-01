import AY78Total


namespace Erdos366.SharedEval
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
variable {κ : Type} {F : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]

def menu (T : Series u) (P : α → Type) (J : Sector) (π : ∀ j i, G i →+ F j i)
    (q : List κ) (a : κ → ℝ) {h : ℝ} (ha : ∀ j, a j ≤ h) :=
  targets P (q.map fun j => tapTest T J (π j) (ha j))

def Reads (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (r : Tree β δ)
    (π : ∀ j i, G i →+ F j i) (q : List κ) (a : κ → ℝ)
    {h : ℝ} (ha : ∀ j, a j ≤ h) (p : Asymptotic u) :=
  ProjectedQuote Γ I m z r (menu T P (rootSector r) π q a ha) p

variable {z : β → ∀ i, P i → G i} {π : ∀ j i, G i →+ F j i} {q : List κ}
    {a : κ → ℝ} {h : ℝ} {ha : ∀ j, a j ≤ h} {p b : Asymptotic u}
    {l : ∀ i, Q i → P i} {v : ∀ i, Q i → G i}

theorem read_eq (ht : Ordered I r) (hz : Stocks Γ z r)
    (s : Reads Γ I m z r π q a ha p) (f : FreePath Γ Λ l b)
    (y : Stable Λ I m (pull z l) r v) :
    sequential (asks T (fun j i => π j i ∘ v i) q a) Λ (fun _ => id) = p := by
  apply unique_projection ht hz _ s
  refine ⟨Q,_,_,Λ,l,b,v,f,y,?_⟩
  simp only [menu,Erdos366.DigitMotion.targets,joint,asks,List.map_map,Function.comp_def,sendRequest,point,tapTest,ticket]

end
end Erdos366.SharedEval
