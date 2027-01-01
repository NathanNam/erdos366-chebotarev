import AS76Visible
import AS76Design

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
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {d : α → ℝ}

theorem visible_cut (g : Plan) (A : Env X) (J : Sector) (v : X → Vec ι) (H : ℝ) :
    Visible (cutPath g A J v H) := by
  intro α u T P _ _ Γ j s b hj h
  have e := cut_taps (j := j)
    (b := fun i => cut (b i) v g.r g.d₁ g.p₁ H s) keep g.d₂ g.p₂ H s h
  obtain ⟨m,h₂,d₂,q₂,t₂⟩ := e
  obtain ⟨n,h₁,d₁,q₁,t₁⟩ := cut_taps (b := b) v g.d₁ g.p₁ H s m
  refine ⟨n,fun hx => ?_⟩
  have z := h₂ (h₁ hx)
  have u₀ := assigns hj z
  refine ⟨z,?_⟩
  change (canonical Γ).Sees (stageRead T g A J v H s) (sample Γ j)
  unfold stageRead readings
  simp only [World.sees_sup]
  exact ⟨⟨⟨sees_single u₀ d₁,sees_single u₀ q₁⟩,sees_single u₀ t₁⟩,
    ⟨⟨sees_single u₀ d₂,sees_single u₀ q₂⟩,sees_single u₀ t₂⟩⟩

theorem visible (h : Layout I S H F r x t p v) : Visible p := by
  induction h with
  | leaf => exact visible_stay _
  | node _ _ _ _ l k => exact visible_follow (visible_follow l k) (visible_cut _ _ _ _ _)

end
end Erdos366.BaseChange
