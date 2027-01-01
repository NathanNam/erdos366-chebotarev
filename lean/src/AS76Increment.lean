import AS76Block
import AS76Cost
import AS76List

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
theorem raw_increment (h : Same p f Γ k I S H F r x t v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hd : ∀ᶠ i in u, 0 ≤ d i) (m : Launched Γ k d f x t Δ)
    (h0 : Supplied Γ f x t) (a : Request T P) :
    |Δ.inc a.probe (fun i => a.port i ∘ (k i).run.back) - Γ.inc a.probe a.port| ≤
      error u ι t d H S := by
  let c := fun i => (a.probe.b i).comap (fun z : P i × a.probe.Y i => (a.port i z.1,z.2))
  have hp := perturb h ht hx hS hH hd m h0 a.probe.B c (Γ.att a.probe a.port).sep
  have e : factors Δ a.probe.B (fun i => (c i).comap (along (k i).run (a.probe.Y i))) =
      (Δ.att a.probe (fun i => a.port i ∘ (k i).run.back)).price := by
    apply Asymptotic.mk_congr
    filter_upwards with i
    dsimp only [c,Ctx.att]
    rw [Body.comap_comap]
    rfl
  have l : factors Γ a.probe.B c = (Γ.att a.probe a.port).price := rfl
  rw [e,l] at hp
  unfold Ctx.inc
  rw [sub_sub_sub_cancel_right]
  exact hp

omit [Fintype X] [Nonempty X] in
theorem list_increment (h : Same p f Γ k I S H F r x t v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hd : ∀ᶠ i in u, 0 ≤ d i) (m : Launched Γ k d f x t Δ)
    (h0 : Supplied Γ f x t) (l : List (Request T P)) :
    |sequential l Δ (fun i => (k i).run.back) - sequential l Γ (fun _ => id)| ≤
      error u ι t d H S := by
  by_cases hl : l = []
  · subst l
    rw [sequential,sequential,sub_self,abs_zero]
    have e := net h ht hx hS hH hd m h0
    exact le_trans e.1 e.2
  obtain ⟨a,ha⟩ := package_list l hl
  rw [ha,ha]
  exact raw_increment h ht hx hS hH hd m h0 a

end
end Erdos366.BaseChange
