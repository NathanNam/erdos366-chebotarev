import CN11Final
namespace Erdos366.LinearGate
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice Erdos366.Projection
open Erdos366.MixedGate Erdos366.RemovalGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u} {β : Type}
    {I J B C : Sector} {r H : ℝ} {t : Tree β Unit}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Γ : Ctx T P} {Δ : Ctx T Q}
    {j : ∀ i, Q i → P i} {F : Type} [CommRing F] [Finite F]

/-- A finite tap on an old variable descends along free attachments.
One zero increment would not suffice. Repeat the path over every extension. -/
theorem descend {b : Asymptotic u} (e : FreePath Γ Δ j b)
    {D : α → Type} [∀ i, Finite (D i)] [∀ i, AddCommGroup (D i)]
    {s : α → Plane} {x : ∀ i, P i → D i}
    (h : Δ.At s (fun i => x i ∘ j i)) : Γ.At s x := by
  have hs := Ctx.supplies_tap.mpr h
  apply Ctx.supplies_tap.mp
  intro A _ _ Ω k u
  obtain ⟨B,_,_,Λ,f,g,p,v,c⟩ := common e u
  let a : Request T A := ⟨D,Raw.tap s,fun i => x i ∘ k i⟩
  have eq : (fun i => x i ∘ k i ∘ f i) = (fun i => x i ∘ j i ∘ g i) := by
    funext i
    exact congrArg (fun φ => x i ∘ φ) (c i).symm
  change Ω.inc a.probe a.port = 0
  rw [← preserved p a]
  change Λ.inc (Raw.tap s) (fun i => x i ∘ k i ∘ f i) = 0
  rw [eq]
  exact hs v


end
end Erdos366.LinearGate
