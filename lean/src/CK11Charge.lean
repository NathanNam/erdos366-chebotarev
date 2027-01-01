import CK11Join
import CF76Sheet
import CF76Code
import Substitution76
namespace Erdos366.RemovalGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {k : ∀ i, D i → P i} {l : ∀ i, D i → Q i}
    {a b : Asymptotic u}
open Erdos366.ReadingGate Erdos366.DualGate

/-- Evaluate the entire list once on the retained assignment. A single
chain controls the replacement, even with different evaluation choices. -/
theorem read_chain (p : Chain Γ Δ j a) {rows : List (Reading Γ)} {b c : Asymptotic u}
    (x : Bill rows Γ (fun _ => id) b) (y : Bill rows Δ j c) : |c - b| ≤ a := by
  obtain ⟨R,_,_,Ω,k,w,q,f,z,rfl⟩ := x
  obtain ⟨V,fv,nv,Λ,r,l,path,e,comm,bound⟩ := p.lift f
  have m := move_joint z e
  have eq : (fun i => (id ∘ k i) ∘ l i) = (fun i => j i ∘ r i) := funext comm
  rw [eq] at m
  have d : Bill rows Δ j (sequential (q.map (Erdos366.ReadingGate.along l)) Λ (fun _ => id)) :=
    ⟨V,fv,nv,Λ,r,w,_,path,m,rfl⟩
  rw [one_bill p.extension y d,read_along]
  exact bound q

theorem old_list (p : Chain Γ Δ j a) (q : List (Request T P)) :
    |sequential q Δ j - sequential q Γ (fun _ => id)| ≤ a := by
  have aux (Γ : Ctx T P) {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) :
      Bill (q.map (ordinary Γ)) Δ j (sequential q Δ j) := by
    refine ⟨Q,_,_,Δ,fun _ => id,0,q.map (Erdos366.ReadingGate.along j),.start,?_,?_⟩
    · unfold Joint
      induction q with
      | nil => exact .nil
      | cons _ _ ih => exact .cons rfl ih
    · rw [read_along]
      rfl
  exact read_chain p (aux Γ Γ (fun _ => id)) (aux Γ Δ j)

variable {Λ X : Type} [AddCommGroup X]
    {A : Λ → α → Type} [∀ l i, AddCommGroup (A l i)]

/-- A tap may see any additive combination of the retained output tuple.
Separate just the finite range on the retained assignment, before adding
the other family. The identical code then works upstairs. -/
theorem form_list (p : Chain Γ Δ j a) (J : Sector)
    (g : ∀ l i, X →+ A l i) (ok : ∀ l i, Admits (A l i))
    (x : ∀ i, P i → X) {h : ℝ} (d : Λ → ℝ) (hd : ∀ l, d l ≤ h)
    (q : List (Request T P ⊕ Λ)) :
    |billOf T g d q Δ j (fun i => x i ∘ j i) - billOf T g d q Γ (fun _ => id) x| ≤ a := by
  let c := fun l i => Classical.choice (code_exists (ok l i) (fun y => g l i (x i y)))
  let B := fun l i => (c l i).B
  let K := fun i => ∀ l, B l i
  let w : ∀ l i, K i →+ B l i := fun l _ => ⟨⟨fun y => y l,rfl⟩,fun _ _ => rfl⟩
  let y : ∀ i, P i → K i := fun i v l => (c l i).e (g l i (x i v))
  have hf : SameFibres g w x y := by
    intro l i b c'
    exact ⟨fun e => congrArg (c l i).e e,(c l i).sep b c'⟩
  have hg : SameFibres g w (fun i => x i ∘ j i) (fun i => y i ∘ j i) :=
    fun l i b c' => hf l i _ _
  rw [sheet_price J d hd q Δ j hg,sheet_price J d hd q Γ (fun _ => id) hf]
  have bound := old_list p ((sheet T J w d hd q).map (sendRequest T (fun _ => id) y))
  rw [reindex_joint] at bound
  exact bound
end
end Erdos366.RemovalGate
