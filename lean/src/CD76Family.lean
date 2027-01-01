import CD76Product
import CD76Install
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

variable [Fintype κ]

/-- The tests may mix any coordinates through site-dependent additive
maps. Finite rings, reductions, height and list all come after y. -/
def AllTests (Γ : Ctx T P) (I : Sector) (z : ∀ a, β → ∀ i, P i → R a)
    (t : Tree β Unit) (H : κ → ℝ) (Δ : Ctx T Q) (j : ∀ i, Q i → P i)
    (y : ∀ a i, Q i → R a) (e : Asymptotic u) : Prop :=
  ∀ {F : κ → α → Type} [∀ a i, Finite (F a i)] [∀ a i, Ring (F a i)]
    (φ : ∀ a i, R a →+* F a i) (h : ℝ), 0 ≤ h → (∀ a, h ≤ H a) →
    ∀ q : Schedule T P (Fibre F) (rootSector t) h,
      let z' : β → ∀ i, P i → Fibre F i := fun n i x a => φ a i (z a n i x)
      let w : ∀ i, Q i → Fibre F i := fun i x a => φ a i (y a i x)
      ∃ r, (∀ r', Separate Γ I z' t q r' ↔ r' = r) ∧ |joint q Δ j w - r| ≤ e

theorem all_tests {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (can : ∀ a, Available Γ I (z a) t (H a) (B a) (E a)) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : ∀ a i, Q i → R a),
      Γ.Ext Δ j ∧ Chain Γ Δ j (∑ a, E a) ∧
      (∀ a, Realized Δ I (fun n i => z a n i ∘ j i) t (H a) (B a) (y a)) ∧
      AllTests Γ I z t H Δ j y (∑ a, E a) := by
  obtain ⟨Q,fq,nq,Δ,j,y,ch,hy⟩ := install can Finset.univ
  have good := fun a => hy a (Finset.mem_univ _)
  refine ⟨Q,fq,nq,Δ,j,y,ch.extension,ch,good,?_⟩
  intro F _ _ φ h ha hh q z' w
  refine Erdos366.MixedGate.product_price (F := F) (w := w) (z := z') hd ht
    (fun a => (can a).1 (φ a)) ch ?_ ?_ q
  · intro a
    filter_upwards [(good a).1] with i hi
    intro x y e
    exact congrArg (φ a i) (hi e)
  · intro a D _ _ Ξ l ext v s
    exact (good a).2.2.2 (φ a) h ha (hh a) ext v s

end
end Erdos366.MixedGate
