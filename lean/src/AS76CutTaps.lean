import AS76SupplyTap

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
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {d : α → ℝ}

variable {b : ∀ i, Body (T.lab i) X} {r : ℕ}

omit [Nonempty X] in
theorem cut_taps {j : ∀ i, P i → X × Fresh ι r}
    (v : X → Vec ι) (a : ℝ) (Q : Plane) (H s : ℝ)
    (h : HasBody Γ j (fun i => cut (b i) v r a Q H s)) :
    HasBody Γ (fun i => Prod.fst ∘ j i) b ∧
    (AtZero Γ (fun i => Prod.fst ∘ j i) → AtZero Γ j) ∧
    Γ.At (X := fun _ => Box ι r) (fun _ => up (s*a))
      (fun i => diff (reduce r ∘ v) ∘ j i) ∧
    Γ.At (X := fun _ => Box ι r) (fun _ => s • Q)
      (fun i => discarded ∘ j i) ∧
    Γ.At (X := fun _ => Vec ι) (fun _ => up (s*H))
      (fun i => vector r v ∘ j i) := by
  unfold cut attach Splice.base at h
  obtain ⟨c,h₃⟩ := split_body h
  obtain ⟨d,h₂⟩ := split_body c
  obtain ⟨e,h₁⟩ := split_body d
  obtain ⟨u,m⟩ := split_body e
  refine ⟨move_body Prod.fst u,?_,take_tap _ _ h₁,take_tap _ _ h₂,take_tap _ _ h₃⟩
  intro hx
  apply zero_pair hx
  have hF := move_body Prod.snd m
  unfold Splice.pair at hF
  obtain ⟨l,k⟩ := split_body hF
  exact zero_pair (take_tap _ _ l) (take_tap _ _ k)

end
end Erdos366.BaseChange
