import CD76Final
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
variable {G B : α → Type} [∀ i, Finite (G i)] [∀ i, Ring (G i)]
    [∀ i, Finite (B i)] [∀ i, Ring (B i)]
    {β : Type} {I : Sector} {t : Tree β Unit}
    {x : β → ∀ i, P i → G i} {y : ∀ i, P i → G i}

/-- Further finite reduction of a stable witness, including all its extensions. -/
theorem stable_image (ht : Ordered I t) (ψ : ∀ i, G i →+* B i)
    (a : Stable Γ I (times G) x t y) :
    Stable Γ I (times B) (fun n i => ψ i ∘ x n i) t (fun i => ψ i ∘ y i) := by
  refine ⟨⟨?_,a.1.2.map (fun i => ψ i)⟩,?_⟩
  · filter_upwards [a.1.1] with i hi
    intro w w' e
    exact congrArg (ψ i) (hi e)
  intro Q _ _ Δ j e
  exact map_run (g := times B) ht (fun i => (ψ i).toAddMonoidHom)
    (fun _ i b c => map_mul (ψ i) b c) (a.2 e)

end
end Erdos366.OmitGate
