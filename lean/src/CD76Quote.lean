import CD76Chain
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

variable {β δ : Type} {t : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}

/-- One joint charge. No separate charges for individual test maps. -/
theorem compare_chain {r e : Asymptotic u} {q : Schedule T P G (rootSector t) h}
    {v : ∀ i, Q i → G i} (a : ProjectedQuote Γ I m z t q r) (ch : Chain Γ Δ j e)
    (ty : Δ.Typed (rootSector t) v) (hv : Matches Δ I m (pull z j) t h v) :
    |joint q Δ j v - r| ≤ e := by
  obtain ⟨D,_,_,Ξ,l,b,x,p,y,rfl⟩ := a
  obtain ⟨U,_,_,Λ,f,g,d,u,w,c⟩ := ch.lift p
  have f₁ : (fun i => l i ∘ g i) = (fun i => j i ∘ f i) := funext w
  have f₂ : pull (pull z l) g = pull (pull z j) f :=
    congrArg (pull z) f₁
  have z' := stable_pull y u
  rw [f₂] at z'
  have eq := exchange_projected (x := fun i => v i ∘ f i) q (fun i => j i ∘ f i)
    (ty.ext (extends_free d)) z'.1.1 (hv (extends_free d) _ z')
  have left := preserved_list d (q.map (sendRequest T j v))
  rw [reindex_joint,eq] at left
  have right := c (q.map (sendRequest T l x))
  rw [reindex_joint q l x Λ g,f₁,left] at right
  exact right

/-- Earlier packets keep the matching property after later installations. -/
theorem matches_ext {v : ∀ i, P i → G i} (hv : Matches Γ I m z t h v) (ex : Γ.Ext Δ j) :
    Matches Δ I m (pull z j) t h (fun i => v i ∘ j i) := by
  intro D _ _ Ξ l e w s
  exact hv (ex.trans e) w s

end
end Erdos366.MixedGate
