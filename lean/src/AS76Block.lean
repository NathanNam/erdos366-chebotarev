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

variable {R : α → Type} [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]

def factors (Γ : Ctx T P) (C : ∀ i, Env (R i)) (c : ∀ i, Body (T.lab i) (P i × R i)) :=
  Asymptotic.mk u fun i => ((Γ.b i).comap Prod.fst + c i).cost ((Γ.A i).prod (C i))

omit [Fintype X] [Nonempty X] in
theorem perturb (h : Same p f Γ k I S H F r x t v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hd : ∀ᶠ i in u, 0 ≤ d i) (m : Launched Γ k d f x t Δ)
    (h0 : Supplied Γ f x t) (C : ∀ i, Env (R i)) (c : ∀ i, Body (T.lab i) (P i × R i))
    (hc : ∀ᶠ i in u, ((Γ.b i).comap Prod.fst + c i).Sep) :
    |(factors Δ C (fun i => (c i).comap (along (k i).run (R i))) - Δ.price) -
     (factors Γ C c - Γ.price)| ≤ error u ι t d H S := by
  have free := pad_free h0
  have e : factors (Γ.more (pad Γ f x t)) C c = factors Γ C c := free_factor C c hc free
  rw [← e,← free.price]
  unfold factors Ctx.price error
  rw [← Asymptotic.mk_sub,← Asymptotic.mk_sub,← Asymptotic.mk_sub,← Asymptotic.mk_abs]
  apply Asymptotic.mk_mono
  filter_upwards [h,Γ.sep,hd,hc] with i hi hb hs hj
  let := Fintype.ofFinite (R i)
  have hy : (((Γ.b i + pad Γ f x t i).comap Prod.fst) + c i).Sep := by
    rw [Body.comap_add,add_right_comm]
    exact hj.add_right _
  rw [congrFun m.1 i,congrFun m.2 i]
  exact fresh hi.2 hS hH ht (replace_inputs hi.1.lower hx)
    (hb.add_right _) (with_floors (Γ.b i) _ t) hs (C i) (c i) hy

end
end Erdos366.BaseChange
