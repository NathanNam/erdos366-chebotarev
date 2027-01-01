import AT76Menu
import AT76Eval

namespace Erdos366.TapPrice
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


/-- Joint charge in the original context. The menu and term precede all
the auxiliary variables. All fresh blocks come from supplied requests. -/
def Quote (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (t : Tree β δ) (q : Menu T P h) (r : Asymptotic u) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (v : ∀ i, Q i → G i),
    FreePath Γ Δ j b ∧ Stable Δ I m (pull z j) t v ∧ r = bill q Δ j v

theorem quote_exists {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hz : Stocks Γ z t) (m : δ → ∀ i, G i →+ G i →+ G i)
    (q : Menu T P h) : ∃ r, Quote Γ I m z t q r := by
  obtain ⟨Q,_,_,Δ,j,b,v,p,y⟩ := evaluate hd ht hz m
  exact ⟨_,Q,_,_,Δ,j,b,v,p,y,rfl⟩

/-- Supply at the comparison height, tested only against actual evaluations,
also when those evaluations need more variables. -/
def Matches (Δ : Ctx T Q) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, Q i → G i) (t : Tree β δ) (h : ℝ) (x : ∀ i, Q i → G i) :=
  ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {Ξ : Ctx T D}
    {l : ∀ i, D i → Q i}, Δ.Ext Ξ l → ∀ v : ∀ i, D i → G i,
      Stable Ξ I m (pull z l) t v →
      (canonical Ξ).At (up h) (port Ξ (fun i => x i ∘ l i) - port Ξ v)

theorem compare_price {r ε : Asymptotic u} {q : Menu T P h} {v : ∀ i, Q i → G i}
    (a : Quote Γ I m z t q r) (e : Γ.Ext Δ j) (k : Margin Γ Δ j ε)
    (hv : Matches Δ I m (pull z j) t h v) : |bill q Δ j v - r| ≤ ε := by
  obtain ⟨D,_,_,Ξ,l,b,x,p,y,rfl⟩ := a
  obtain ⟨U,_,_,Λ,f,g,d,u,w,c⟩ := repeat_path p e k
  have f₁ : (fun i => l i ∘ g i) = (fun i => j i ∘ f i) := funext w
  have f₂ : pull (pull z l) g = pull (pull z j) f :=
    congrArg (pull z) f₁
  have z' := stable_pull y u
  rw [f₂] at z'
  have eq := exchange q (fun i => j i ∘ f i) (hv (extends_free d) _ z')
  have left := preserved_list d (q.map (bind T j v))
  rw [reindex,eq] at left
  have right := list_bound c (q.map (bind T l x))
  rw [reindex q l x Λ g,f₁,left] at right
  exact right

end
end Erdos366.TapPrice
