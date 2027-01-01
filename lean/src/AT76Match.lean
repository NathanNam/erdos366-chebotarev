import AT76Choice
import AT76See

namespace Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {X Y ι β δ α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y} {p : Path A B}
    {I : Sector} {H S s h : ℝ} {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {φ : ∀ i, Vec ι →+ G i}

def output (φ : ∀ i, Vec ι →+ G i) (v : Y → Vec ι) (k : ∀ i, Copy (Γ.A i) Y) :=
  fun i z => φ i (v ((k i).top z))

theorem match_shadow (a : Layout I S H F r x t p v)
    (b : Same p f Γ k I S H F r x t v) (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (g : AtZero Γ f) (hs : 0 ≤ s) (ha : 0 ≤ h) (hh : h * 3^depth t ≤ 3*(s*H))
    (hf : Compatible F φ m) :
    Matches Δ I m (pull (inputs φ x f) (fun i => (k i).run.back)) t h (output φ v k) := by
  intro D _ _ Ξ l e w z
  have d := see_after a b c g e
  have cover := observed_covers ht hx (valid a hS hH ht hx).2.2 hs d φ m hf
  refine apply_cover cover ?_ (z.2 Ξ.ext_refl) ha hh
  intro n
  filter_upwards [b] with i hi
  funext ω
  exact congrArg (fun v => φ i (x n v)) (congrFun hi.1.over
    (l i (Internal.World.generic Ξ i ω))).symm

omit [Fintype X] [Nonempty X] in
theorem uniform (b : Same p f Γ k I S H F r x t v)
    (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (hs : 0 ≤ s) (g : Supplied Γ f x t) :
    Margin Γ Δ (fun i => (k i).run.back) (error u ι t (fun _ => s) H S) := by
  have hd : ∀ᶠ _i in (u : Filter α), 0 ≤ s := .of_forall fun _ => hs
  obtain ⟨l,r⟩ := net b ht hx hS hH hd c g
  refine ⟨l.trans r,?_⟩
  intro R _ _ C z y _
  exact perturb b ht hx hS hH hd c g C z y

end
end Erdos366.TapPrice
