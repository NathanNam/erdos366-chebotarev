import CE76Image
import CE76Lists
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

/-- Forget, repeat or permute components, then reduce each in its own ring. -/
def pick (σ : ρ → κ) (ψ : ∀ b i, F (σ b) i →+* V b i) :
    ∀ i, Fibre F i →+ Fibre V i := fun i =>
  { toFun := fun x b => ψ b i (x (σ b))
    map_zero' := funext fun b => map_zero (ψ b i)
    map_add' := fun x y => funext fun b => map_add (ψ b i) (x (σ b)) (y (σ b)) }

variable {w : ∀ i, P i → Fibre F i} {z : β → ∀ i, P i → Fibre F i}

theorem together_pick (ht : Ordered I t) (σ : ρ → κ)
    (ψ : ∀ b i, F (σ b) i →+* V b i) (a : Together Γ I z t w) :
    Together Γ I (fun n i => pick σ ψ i ∘ z n i) t (fun i => pick σ ψ i ∘ w i) :=
  fun b => stable_image ht (ψ b) (a (σ b))

/-- The very same free path witnesses the cost of the smaller list. -/
theorem separate_pick (ht : Ordered I t) (σ : ρ → κ)
    (ψ : ∀ b i, F (σ b) i →+* V b i)
    {q : Schedule T P (Fibre V) (rootSector t) h} {r : Asymptotic u}
    (a : Separate Γ I z t (route (pick σ ψ) q) r) :
    Separate Γ I (fun n i => pick σ ψ i ∘ z n i) t q r := by
  obtain ⟨Q,fq,nq,Δ,j,c,v,path,tog,rfl⟩ := a
  exact ⟨Q,fq,nq,Δ,j,c,fun i => pick σ ψ i ∘ v i,path,together_pick ht σ ψ tog,
    joint_via _ _ _ _ _⟩

end
end Erdos366.OmitGate
