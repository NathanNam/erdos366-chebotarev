import CE76Pick
import CE76Plan
namespace Erdos366.OmitGate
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
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
variable {κ ρ β : Type}
    {F : κ → α → Type} [∀ a i, Finite (F a i)] [∀ a i, Ring (F a i)]
    {V : ρ → α → Type} [∀ b i, Finite (V b i)] [∀ b i, Ring (V b i)]
    {I : Sector} {t : Tree β Unit} {h : ℝ}
variable {z : β → ∀ i, P i → Fibre F i} {x y : Asymptotic u} {m n L e G : ℕ} {S : ℝ}

/-- One price works in both original term problems. The installed
prices can differ. Both estimates use the actual list, just once. -/
theorem common (ht : Ordered I t) (hn : 0 < n) (hs : 0 ≤ S) (σ : ρ → κ)
    (ψ : ∀ b i, F (σ b) i →+* V b i)
    {q : Schedule T P (Fibre V) (rootSector t) h}
    (a : Priced Γ I z t (route (pick σ ψ) q) L e G m S x)
    (b : Priced Γ I (fun n i => pick σ ψ i ∘ z n i) t q L e G n S y) :
    (∃ r, (∀ r', Separate Γ I z t (route (pick σ ψ) q) r' ↔ r' = r) ∧
      (∀ r', Separate Γ I (fun n i => pick σ ψ i ∘ z n i) t q r' ↔ r' = r) ∧
      Near L e G m S x r ∧ Near L e G n S y r) ∧ Removal L e G m n S (x-y) := by
  obtain ⟨r,ra,xa⟩ := a
  obtain ⟨s,rb,yb⟩ := b
  have he : r = s := (rb r).mp (separate_pick ht σ ψ ((ra r).mpr rfl))
  subst s
  exact ⟨⟨r,ra,rb,xa,yb⟩,removal hn hs xa yb⟩

end
end Erdos366.OmitGate
