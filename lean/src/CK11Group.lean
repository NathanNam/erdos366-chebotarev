import CK11Copy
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
    {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Γ : Ctx T P} {Δ : Ctx T Q}
    {j : ∀ i, Q i → P i} {β : Type} {I : Sector} {t : Tree β Unit}
    {R : Type} [Ring R] {h : ℝ} {z : β → ∀ i, P i → R}

/-- A literal output in a single finite range with congruence in every
finite ring, preserved on all later extensions. -/
def Shadow (Γ : Ctx T P) (I : Sector) (z : β → ∀ i, P i → R)
    (t : Tree β Unit) (h : ℝ) (y : ∀ i, P i → R) :=
  ∃ B : Set R, B.Finite ∧ Realized Γ I z t h B y

theorem keep_shadow {y : ∀ i, P i → R} (v : Shadow Γ I z t h y) (e : Γ.Ext Δ j) :
    Shadow Δ I (fun n i => z n i ∘ j i) t h (fun i => y i ∘ j i) := by
  obtain ⟨B,f,r⟩ := v
  exact ⟨B,f,r.keep e⟩

/-- A single installation is available after any previous installations.
Its replay can be run against any further context. -/
def Packet (Γ : Ctx T P) (I : Sector) (z : β → ∀ i, P i → R)
    (t : Tree β Unit) (h : ℝ) (b : Asymptotic u) :=
  ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i), Γ.Ext Δ j →
    ∃ (V : α → Type) (_ : ∀ i, Finite (V i)) (_ : ∀ i, Nonempty (V i))
      (Ω : Ctx T V) (r : ∀ i, V i → Q i) (y : ∀ i, V i → R),
      Replay Δ Ω r b ∧ Shadow Ω I (fun n i => z n i ∘ j i ∘ r i) t h y

/-- The family is built before the test maps or the other family are used. -/
theorem assemble_side {κ : Type} {x : κ → β → ∀ i, P i → R} {b : Asymptotic u}
    (can : ∀ a, Packet Γ I (x a) t h b) (A : Finset κ) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : κ → ∀ i, Q i → R),
      Replay Γ Δ j (∑ _a ∈ A, b) ∧
      ∀ a ∈ A, Shadow Δ I (fun n i => x a n i ∘ j i) t h (y a) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨_,_,_,Γ,fun _ => id,fun _ _ _ => 0,replay_empty Γ,by simp⟩
  | @insert a A na ih =>
    obtain ⟨Q,fq,nq,Δ,j,y,r,keep⟩ := ih
    obtain ⟨V,fv,nv,Ω,l,v,s,rv⟩ := can a Δ j r.1
    let y' : κ → ∀ i, V i → R := fun b i => y b i ∘ l i
    rw [Finset.sum_insert na,add_comm]
    refine ⟨_,_,_,Ω,fun i => j i ∘ l i,Function.update y' a v,replay_more r s,?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with eq|old
    · subst c
      rw [Function.update_self]
      exact rv
    have ne : c ≠ a := fun e => na (e ▸ old)
    rw [Function.update_of_ne ne]
    exact keep_shadow (keep c old) s.1
end
end Erdos366.RemovalGate
