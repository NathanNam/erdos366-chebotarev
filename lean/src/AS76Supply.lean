import AS76Floor
import OAI.NumberTheory.Beal.ProbeCalculus.FreeProbes

namespace Erdos366.BaseChange
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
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

def Supplied (Γ : Ctx T P) (f : ∀ i, P i → X) (x : β → X → Vec ι) (t : Tree β δ) :=
  Leaves (fun _ n => Γ.At (X := fun _ => Vec ι) 0 (fun i a => x n (f i a))) t

def pad (_Γ : Ctx T P) (f : ∀ i, P i → X) (x : β → X → Vec ι) (t : Tree β δ) :=
  fun i => floors (T.lab i) (replace (f i) x) t

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem pad_free (h : Supplied Γ f x t) : Γ.Free (pad Γ f x t) := by
  induction t with
  | leaf => exact h
  | node _ _ _ _ l k => exact (l h.1).add (k h.2)

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem supplied_ext (h : Supplied Γ f x t)
    {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i} (e : Γ.Ext Δ j) :
    Supplied Δ (fun i => f i ∘ j i) x t := by
  induction t with
  | leaf J n =>
    have a : Γ.At (X := fun _ => Vec ι) 0 (fun i b => x n (f i b)) := h
    exact a.ext e
  | node _ _ _ _ l k => exact ⟨l h.1,k h.2⟩

theorem free_factor {Z : α → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    (C : ∀ i, Env (Z i)) (c : ∀ i, Body (T.lab i) (P i × Z i))
    (hc : ∀ᶠ i in u, ((Γ.b i).comap Prod.fst + c i).Sep)
    {b : ∀ i, Body (T.lab i) (P i)} (h : Γ.Free b) :
    Asymptotic.mk u (fun i => (((Γ.b i + b i).comap Prod.fst + c i).cost
      ((Γ.A i).prod (C i)))) =
    Asymptotic.mk u (fun i => (((Γ.b i).comap Prod.fst + c i).cost
      ((Γ.A i).prod (C i)))) := by
  let Δ : Ctx T (fun i => P i × Z i) :=
    ⟨fun i => (Γ.A i).prod (C i),fun i => (Γ.b i).comap Prod.fst + c i,hc⟩
  have ext : Γ.Ext Δ (fun _ => Prod.fst) :=
    ⟨.of_forall fun _ _ _ _ e => e.1,.of_forall fun i => ⟨c i,rfl⟩⟩
  have a := h (Δ := Δ) (f := fun _ => Prod.fst) ext
  unfold Ctx.price at a
  rw [← show Asymptotic.mk u (fun i => (((Γ.b i).comap Prod.fst + c i).cost
      ((Γ.A i).prod (C i)))) = Asymptotic.mk u (fun i => (Δ.b i).cost (Δ.A i)) from rfl] at a
  rw [← a]
  apply Asymptotic.mk_congr
  filter_upwards with i
  dsimp only [Ctx.more,Δ]
  rw [Body.comap_add,add_right_comm]

end
end Erdos366.BaseChange
