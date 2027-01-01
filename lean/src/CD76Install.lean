import CD76Packet
namespace Erdos366.MixedGate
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
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}
variable {κ β : Type} {t : Tree β Unit} {R : κ → Type} [∀ a, Ring (R a)]
    {B : ∀ a, Set (R a)} {z : ∀ a, β → ∀ i, P i → R a}
    {H : κ → ℝ} {E : κ → Asymptotic u}

/-- Induct over a finite set. All earlier literal outputs are pulled
back at each step. No test schedule or quotient has been selected. -/
theorem install (can : ∀ a, Available Γ I (z a) t (H a) (B a) (E a))
    (A : Finset κ) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : ∀ a i, Q i → R a),
      Chain Γ Δ j (∑ a ∈ A, E a) ∧
      ∀ a ∈ A, Realized Δ I (fun n i => z a n i ∘ j i) t (H a) (B a) (y a) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨_,_,_,Γ,fun _ => id,fun _ _ _ => 0,.start,by simp⟩
  | @insert a A na ih =>
    obtain ⟨Q,fq,nq,Δ,j,y,ch,keep⟩ := ih
    obtain ⟨D,fd,nd,Ξ,l,v,ext,margin,r⟩ := (can a).2 Δ j ch.extension
    let y' : ∀ a i, D i → R a := fun b i => y b i ∘ l i
    rw [Finset.sum_insert na,add_comm]
    refine ⟨D,fd,nd,Ξ,fun i => j i ∘ l i,Function.update y' a v,ch.step ext margin,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with eq|old
    · subst b
      rw [Function.update_self]
      exact r
    have ne : b ≠ a := fun e => na (e ▸ old)
    rw [Function.update_of_ne ne]
    exact (keep b old).keep ext

end
end Erdos366.MixedGate
