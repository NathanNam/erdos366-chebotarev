import AS76Setup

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
open OAI.NumberTheory.Beal.ProbeCalculus.Internal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {d : α → ℝ}

variable {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}

omit [Fintype X] [Nonempty X] in
theorem installed (h : Same p f Γ k I S H F r x t v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hd : ∀ᶠ i in u, 0 ≤ d i) (m : Launched Γ k d f x t Δ) :
    Δ.Typed (rootSector t) (X := fun _ => Vec ι) (fun i => v ∘ (k i).top) ∧
    Δ.At (X := fun _ => Vec ι) 0 (fun i => v ∘ (k i).top) := by
  constructor
  · unfold Ctx.Typed
    rw [m.1]
    filter_upwards [h] with i hi
    exact (valid hi.2 hS hH ht (replace_inputs hi.1.lower hx)).1
  · apply Ctx.at_body
    filter_upwards [h,Γ.sep,hd] with i hi hb hs
    rw [congrFun m.2 i]
    exact (copied hi ht hx hS hH (hb.add_right _) (with_floors (Γ.b i) _ t) (d i) hs).2

omit [Fintype X] [Nonempty X] in
theorem net (h : Same p f Γ k I S H F r x t v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hd : ∀ᶠ i in u, 0 ≤ d i) (m : Launched Γ k d f x t Δ)
    (h0 : Supplied Γ f x t) :
    0 ≤ Δ.price - Γ.price - seeds T p d ∧
    Δ.price - Γ.price - seeds T p d ≤ error u ι t d H S := by
  have e := (pad_free h0).price
  rw [← e]
  unfold Ctx.price seeds error
  rw [← Asymptotic.mk_sub,← Asymptotic.mk_sub,← map_zero (Asymptotic.mk u)]
  constructor
  · apply Asymptotic.mk_mono
    filter_upwards [h,Γ.sep,hd] with i hi hb hs
    have g := (copied hi ht hx hS hH (hb.add_right _) (with_floors (Γ.b i) _ t) (d i) hs).1
    change (0 : ℝ) ≤ (Δ.b i).cost (Δ.A i) - _ - _
    rw [congrFun m.2 i,congrFun m.1 i,← hi.1.fees]
    exact g.2.1
  · apply Asymptotic.mk_mono
    filter_upwards [h,Γ.sep,hd] with i hi hb hs
    have g := (copied hi ht hx hS hH (hb.add_right _) (with_floors (Γ.b i) _ t) (d i) hs).1
    rw [congrFun m.2 i,congrFun m.1 i,← hi.1.fees]
    exact g.2.2.1

end
end Erdos366.BaseChange
