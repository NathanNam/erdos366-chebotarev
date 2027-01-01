import AY78Path
import AY78Pin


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

/-- Common spaces, paths with the same projection and seed cost,
and a single root function realizing the three evaluations. -/
def Shared (t : ℝ) (Γ Δ Ξ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (r : Tree β δ) :=
  ∃ (E : α → Type) (_ : ∀ i, Finite (E i)) (_ : ∀ i, Nonempty (E i))
    (L H W : Ctx T E) (l : ∀ i, E i → P i) (b : Asymptotic u)
    (v : ∀ i, E i → G i), Aligned t L H W ∧
    FreePath Γ L l b ∧ FreePath Δ H l b ∧ FreePath Ξ W l b ∧
    Stable L I m (pull z l) r v ∧ Stable H I m (pull z l) r v ∧ Stable W I m (pull z l) r v

theorem share_eval {A : ∀ i, Env (Q i)} {f : ∀ i, P i → Q i}
    (a : Aligned t Γ Δ Ξ) (x : Γ.Assigns A f) (y : Δ.Assigns A f) (z : Ξ.Assigns A f)
    {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop) (ht : Ordered I r)
    {w : β → ∀ i, Q i → G i} (hw : Stocks (Ctx.base T A) w r)
    (m : δ → ∀ i, G i →+ G i →+ G i) :
    Shared t Γ Δ Ξ I m (pull w f) r := by
  obtain ⟨D,_,_,Ω,j,b,v,path,s⟩ := evaluate hd ht hw m
  have a' : Aligned t (pinned Γ f) (pinned Δ f) (pinned Ξ f) :=
    a.attach (Raw.tap 0) (coded f)
  obtain ⟨E,_,_,L,H,W,l,g,al,p,q,u',el,eh,ew,eq⟩ :=
    three_paths a' (pin_ext x.1) (pin_ext y.1) (pin_ext z.1) path
  refine ⟨E,_,_,L,H,W,fun i => Prod.fst ∘ l i,0+b,fun i => v i ∘ g i,al,
    compose (pin_free x.2) p,compose (pin_free y.2) q,compose (pin_free z.2) u',?_⟩
  have h : pull (pull w f) (fun i => Prod.fst ∘ l i) = pull (pull w j) g := by
    funext n i e
    exact congrArg (w n i) (eq i e)
  rw [h]
  exact ⟨stable_pull s el,stable_pull s eh,stable_pull s ew⟩

end
end Erdos366.SharedEval
