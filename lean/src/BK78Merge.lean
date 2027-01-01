import BK78Names

namespace Erdos366.RecursiveGate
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate
open Erdos366.RawPacket Erdos366.DigitMotion

open Erdos366.GateExpansion
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {I J : Sector}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {β γ : Type} {m : Unit → ∀ i, G i →+ G i →+ G i}
    {x : β → ∀ i, P i → G i} {y : γ → ∀ i, P i → G i}
    {l : Tree β Unit} {r : Tree γ Unit} {v w z : ∀ i, P i → G i}

theorem rewire (a : Stable Γ I m x l v) (f : β → γ)
    (e : ∀ b i t, x b i t = y (f b) i t) :
    Stable Γ I m y (rename f l) v := by
  have eq : x = y ∘ f := funext fun b => funext fun i => funext (e b i)
  subst x
  refine ⟨?_,?_⟩
  · rw [(information f l (fun _ => I) I).1]
    exact a.1
  · intro Q _ _ Λ j h
    exact rename_run (s := l) f (fun b => port Λ (pull y j b)) (a.2 h)

theorem merge {s : Tree γ Unit}
    (a : Stable Γ I m y s v) (b : Stable Γ I m y r w)
    (c : Follows Γ I J (fun i t => m () i (v i t) (w i t)) z) :
    Stable Γ I m y (.node J () s r) z := by
  refine ⟨c.1,?_⟩
  intro Q _ _ Λ j h
  exact ⟨_,_,a.2 h,b.2 h,c.2 h⟩

end
end Erdos366.RecursiveGate
