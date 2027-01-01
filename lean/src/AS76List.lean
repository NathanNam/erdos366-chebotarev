import AS76Supply
import OAI.NumberTheory.Beal.ProbeCalculus.RawProducts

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

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {d : α → ℝ}

/-- The port is on the original context. Later requests may have new
factors of their own but cannot inspect an earlier fresh witness. -/
structure Request (T : Series u) (P : α → Type) where
  R : α → Type
  [fin : ∀ i, Finite (R i)]
  [grp : ∀ i, AddCommGroup (R i)]
  probe : Raw T R
  port : ∀ i, P i → R i

attribute [instance] Request.fin Request.grp

def together (a b : Request T P) : Request T P :=
  ⟨fun i => a.R i × b.R i,a.probe.prod b.probe,fun i x => (a.port i x,b.port i x)⟩

def sequential : List (Request T P) →
    ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)],
      Ctx T Q → (∀ i, Q i → P i) → Asymptotic u
  | [], _, _, _, _, _ => 0
  | a :: l, _, _, _, Γ, j =>
    Γ.inc a.probe (fun i => a.port i ∘ j i) +
    sequential l (Γ.att a.probe (fun i => a.port i ∘ j i)) (fun i => j i ∘ Prod.fst)

omit [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] in
theorem package_list (l : List (Request T P)) (hl : l ≠ []) :
    ∃ a : Request T P, ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
      (Γ : Ctx T Q) (j : ∀ i, Q i → P i),
      sequential l Γ j = Γ.inc a.probe (fun i => a.port i ∘ j i) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a l ih =>
    by_cases e : l = []
    · subst l
      refine ⟨a,?_⟩
      intro Q _ _ Γ j
      rw [sequential,sequential,add_zero]
    obtain ⟨b,hb⟩ := ih e
    refine ⟨together a b,?_⟩
    intro Q _ _ Γ j
    rw [sequential,hb]
    exact (Γ.inc_prod a.probe b.probe (fun i => a.port i ∘ j i)
      (fun i => b.port i ∘ j i)).symm

end
end Erdos366.BaseChange
