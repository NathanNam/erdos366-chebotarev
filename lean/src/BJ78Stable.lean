import BJ78Lift
import BJ78Label

namespace Erdos366.BinaryGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.GateExpansion Erdos366.QuotientTerm
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {I B C J : Sector}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i}

/-- Only the input product to a persistent fragment is replaced. The
fragment itself, its sector and the extension maps remain unchanged. -/
theorem replace_source {x' : ∀ i, P i → G i} (f : Follows Γ I J x y)
    (he : ∀ᶠ i in u, ∀ w, x i w = x' i w) : Follows Γ I J x' y := by
  refine ⟨f.1,?_⟩
  intro Q _ _ Λ l e
  have a := f.2 e
  refine ⟨a.1,?_⟩
  intro h
  obtain ⟨c,hc⟩ := a.2 h
  refine ⟨c,hc.congr ?_⟩
  filter_upwards [he] with i hi
  funext w
  exact congrArg (· - _) (hi (l i (Internal.World.generic Λ i w)))

def tree (B C J : Sector) : Tree Bool Unit :=
  .node J () (.leaf B false) (.leaf C true)

theorem stabilize (B C : Sector) (m : ∀ i, G i →+ G i →+ G i)
    (v : Bool → ∀ i, P i → G i)
    (f : Follows Γ I J x y)
    (he : ∀ᶠ i in u, ∀ w, x i w = m i (v false i w) (v true i w)) :
    Stable Γ I (fun _ => m) v (tree B C J) y := by
  refine ⟨f.1,?_⟩
  intro Q _ _ Λ l e
  exact ⟨_,_,rfl,rfl,(replace_source f he).2 e⟩

end
end Erdos366.BinaryGate
