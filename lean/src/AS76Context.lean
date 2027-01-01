import AS76Increment
import AS76Witness
import AS76Recover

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

/-- Output and change in sequential costs in the same context. -/
def Estimate (p : Path A B) (Γ : Ctx T P) (k : ∀ i, Copy (Γ.A i) Y)
    (x : β → X → Vec ι) (t : Tree β δ) (v : Y → Vec ι)
    (d : α → ℝ) (H S : ℝ) (f : ∀ i, P i → X) (Δ : Ctx T (fun i => (k i).V)) :=
  Launched Γ k d f x t Δ ∧ Γ.Ext Δ (fun i => (k i).run.back) ∧
  Δ.Typed (rootSector t) (X := fun _ => Vec ι) (fun i => v ∘ (k i).top) ∧
  Δ.At (X := fun _ => Vec ι) 0 (fun i => v ∘ (k i).top) ∧
  (0 ≤ Δ.price - Γ.price - seeds T p d ∧
    Δ.price - Γ.price - seeds T p d ≤ error u ι t d H S) ∧
  (∀ l : List (Request T P), |sequential l Δ (fun i => (k i).run.back) -
    sequential l Γ (fun _ => id)| ≤ error u ι t d H S) ∧
  ∀ s : ℝ, d = (fun _ => s) → (AtZero Γ f ∨ Determines x t) →
    (canonical Δ).Sees (p.read T s) (sample Δ (fun i => (k i).top))

def Over (p : Path A B) (I : Sector) (S H : ℝ) (F : δ → Law ι) (r : Design)
    (x : β → X → Vec ι) (t : Tree β δ) (v : Y → Vec ι)
    (Γ : Ctx T P) (f : ∀ i, P i → X) :=
  ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I S H F r x t v ∧
    ∀ d : α → ℝ, (∀ᶠ i in u, 0 ≤ d i) →
      ∃ Δ, Estimate p Γ k x t v d H S f Δ

theorem in_context (l : Layout I S H F r x t p v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hf : Γ.Local (fun _ => A) f) (h0 : Supplied Γ f x t) :
    Over p I S H F r x t v Γ f := by
  obtain ⟨k,h⟩ := same_exists l hf
  refine ⟨k,h,fun d hd => ?_⟩
  obtain ⟨Δ,m⟩ := assemble h ht hx hS hH hd
  obtain ⟨ty,at0⟩ := installed h ht hx hS hH hd m
  refine ⟨Δ,m,extends_ctx h m,ty,at0,net h ht hx hS hH hd m h0,
    list_increment h ht hx hS hH hd m h0,?_⟩
  rintro s rfl z
  exact witness l h m (z.elim id (recover h0))

theorem in_extension (l : Layout I S H F r x t p v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hf : Γ.Local (fun _ => A) f) (h0 : Supplied Γ f x t)
    {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
    {j : ∀ i, Q i → P i} (e : Γ.Ext Ξ j) :
    Over p I S H F r x t v Ξ (fun i => f i ∘ j i) :=
  in_context l ht hx hS hH (hf.ext e) (supplied_ext h0 e)

end
end Erdos366.BaseChange
