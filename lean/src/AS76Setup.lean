import AS76Family
import AS76Supply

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

def Same (p : Path A B) (f : ∀ i, P i → X) (Γ : Ctx T P)
    (k : ∀ i, Copy (Γ.A i) Y) (I : Sector) (S H : ℝ) (F : δ → Law ι)
    (r : Design) (x : β → X → Vec ι) (t : Tree β δ) (v : Y → Vec ι) :=
  ∀ᶠ i in u, Fits p (f i) (k i) I S H F r x t v

def Launched (Γ : Ctx T P) (k : ∀ i, Copy (Γ.A i) Y) (d : α → ℝ)
    (f : ∀ i, P i → X) (x : β → X → Vec ι) (t : Tree β δ)
    (Δ : Ctx T (fun i => (k i).V)) :=
  Δ.A = (fun i => (k i).E) ∧ Δ.b =
    (fun i => (k i).run.body (Γ.b i + pad Γ f x t i) (d i))

def seeds (T : Series u) (p : Path A B) (d : α → ℝ) :=
  Asymptotic.mk u fun i => p.seeds (T.lab i) (d i)

def error (u : Ultrafilter α) (ι : Type) [Fintype ι] (t : Tree β δ)
    (d : α → ℝ) (H S : ℝ) :=
  Asymptotic.mk u fun i => width ι t (d i) H S

theorem same_exists (h : Layout I S H F r x t p v) (hf : Γ.Local (fun _ => A) f) :
    ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I S H F r x t v := by
  choose k hk using fun i => copy_exists h (Γ.A i) (f i)
  exact ⟨k,hf.mono fun i hi => hk i hi⟩

omit [Fintype X] [Nonempty X] in
theorem assemble (h : Same p f Γ k I S H F r x t v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hd : ∀ᶠ i in u, 0 ≤ d i) :
    ∃ Δ, Launched Γ k d f x t Δ := by
  have sep : ∀ᶠ i in u, ((k i).run.body (Γ.b i + pad Γ f x t i) (d i)).Sep := by
    filter_upwards [h,Γ.sep,hd] with i hi hb hs
    exact ((copied hi ht hx hS hH (hb.add_right _) (with_floors (Γ.b i) _ t) (d i) hs).1).1
  exact ⟨⟨_,_,sep⟩,rfl,rfl⟩

omit [Fintype X] [Nonempty X] in
theorem extends_ctx (h : Same p f Γ k I S H F r x t v)
    (m : Launched Γ k d f x t Δ) :
    Γ.Ext Δ (fun i => (k i).run.back) := by
  constructor
  · unfold Ctx.Local
    rw [m.1]
    exact .of_forall fun i => (k i).run.local_map
  · filter_upwards [h] with i hi
    rw [congrFun m.2 i,fixed_body hi.1,Body.comap_add,add_comm,add_assoc]
    exact ⟨_,rfl⟩

end
end Erdos366.BaseChange
