import AS76Access
import AS76Cost

namespace Erdos366.BaseChange
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm
open scoped Classical
open Filter

variable {X Y Z U V W ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {D : Env U} {E : Env V} {G : Env W}
    {I J : Sector} {H S s a : ℝ} {p : Path A B} {p' : Path D E} {q : Path B C} {q' : Path E G}
    {σ : U → X} {τ : V → Y} {ρ : W → Z}

variable {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {d : α → ℝ}

variable {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}

theorem witness (l : Layout I S H F r x t p v) (h : Same p f Γ k I S H F r x t v)
    (m : Launched Γ k (fun _ => s) f x t Δ) (z : AtZero Γ f) :
    (canonical Δ).Sees (p.read T s) (sample Δ (fun i => (k i).top)) := by
  have upper : Δ.Local (fun _ => B) (fun i => (k i).top) := by
    unfold Internal.Ctx.Local
    rw [m.1]
    exact h.mono fun i hi => hi.1.upper
  have body : HasBody Δ (fun i => (k i).top)
      (fun i => p.body (0 : Body (T.lab i) X) s) := by
    filter_upwards [h] with i hi
    exact ⟨_,(congrFun m.2 i).trans (fixed_body hi.1 _ _)⟩
  have a := (visible l Δ _ s (fun _ => 0) upper body).2
  unfold AtZero at z
  have b := z.ext (extends_ctx h m)
  refine (a ?_).2
  exact b.congr (h.mono fun i hi => hi.1.over.symm)

end
end Erdos366.BaseChange
