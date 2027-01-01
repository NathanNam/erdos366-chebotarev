import CC77Finish
import AU76Separate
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

/-- Consecutive extensions with a bound on each step. We do not
postulate a margin for the composite extension. -/
inductive Chain (Γ : Ctx T P) : ∀ {Q : α → Type} [∀ i, Finite (Q i)]
    [∀ i, Nonempty (Q i)], Ctx T Q → (∀ i, Q i → P i) → Asymptotic u → Prop where
  | start : Chain Γ Γ (fun _ => id) 0
  | step {Q D : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
      [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      {Δ : Ctx T Q} {Ξ : Ctx T D}
      {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i} {b e : Asymptotic u}
      (prev : Chain Γ Δ j b) (ext : Δ.Ext Ξ l) (m : Margin Δ Ξ l e) :
      Chain Γ Ξ (fun i => j i ∘ l i) (b + e)

variable {b r : Asymptotic u} {f : ∀ i, D i → P i}

theorem Chain.extension (p : Chain Γ Δ j b) : Γ.Ext Δ j := by
  induction p with
  | start => exact Γ.ext_refl
  | step _ e _ ih => exact ih.trans e

/-- Move a free evaluation through an entire chain. A single commuting
square works for every list. The comparison cost is the sum of step
errors, regardless of the lengths of the evaluation and the list. -/
theorem Chain.lift (p : Chain Γ Ξ f b) (a : FreePath Γ Δ j r) :
    ∃ (U : α → Type) (_ : ∀ i, Finite (U i)) (_ : ∀ i, Nonempty (U i))
      (Λ : Ctx T U) (v : ∀ i, U i → D i) (w : ∀ i, U i → Q i),
      FreePath Ξ Λ v r ∧ Δ.Ext Λ w ∧ (∀ i, j i ∘ w i = f i ∘ v i) ∧
      ∀ L : List (Request T Q),
        |sequential L Λ w - sequential L Δ (fun _ => id)| ≤ b := by
  induction p with
  | start =>
    refine ⟨_,_,_,Δ,j,fun _ => id,a,Δ.ext_refl,fun _ => rfl,?_⟩
    intro L
    rw [sub_self,abs_zero]
  | @step Q' D' _ _ _ _ X Y g k b e _ ext m ih =>
    obtain ⟨U,fu,nu,Λ,v,w,q,u,c,h⟩ := ih
    obtain ⟨V,fv,nv,Ω,d,z,t,i,comm,budget⟩ := repeat_path q ext m
    refine ⟨V,fv,nv,Ω,d,fun i => w i ∘ z i,t,u.trans i,?_,?_⟩
    · intro a
      change (j a ∘ w a) ∘ z a = g a ∘ (k a ∘ d a)
      rw [c a,← comm a]
      rfl
    intro L
    have now := list_bound budget
      (L.map (fun s => (⟨s.R,s.probe,fun i => s.port i ∘ w i⟩ : Request T U)))
    rw [reindex_price L w Ω z,reindex_price L w Λ (fun _ => id)] at now
    rw [add_comm b e]
    exact (abs_sub_le _ (sequential L Λ w) _).trans (add_le_add now (h L))

end
end Erdos366.MixedGate
