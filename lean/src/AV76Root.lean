import AV76Budget
import AV76Upper


namespace Erdos366.Literal
open Erdos366.TapPrice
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

/-- The price of the literal tap above the installed context is at most
the sum for raising the leaf taps. No ultrafilter cofinality is needed. -/
theorem literal_bound (a : Layout I S H F r x t p v)
    (b : Same p f Γ k I S H F r x t v) (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (hf : Γ.Local (fun _ => A) f) (g : AtZero Γ f)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (he : 0 < depth t → h ≤ s*H)
    {n : ℕ} (hv : Fits v n) :
    (raise Δ h (fun i => v ∘ (k i).top)).price - Δ.price ≤
      Asymptotic.const u (leafBudget x h t) := by
  let src := fun i => p.back ∘ (k i).top
  have entry := old_assignment b c hf g
  have e := leaves_ext src x h t Δ
  have supply := literal_supply a b c hS hH ht hx g hs hh he hv e
    (leaves_raised src x h t Δ)
  have price := already_supplied (z := fun i => v ∘ (k i).top)
    (leaves_env src x h t Δ) e supply
  exact (sub_le_sub price le_rfl).trans (price_leaves entry hx hh)

omit [Fintype X] [Nonempty X] in
theorem price_zero
    (b : Same p f Γ k I S H F r x t v) (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (hs : 0 ≤ s) :
    (raise Δ 0 (fun i => v ∘ (k i).top)).price - Δ.price = 0 := by
  have z := (installed b ht hx hS hH (.of_forall fun _ => hs) c).2
  unfold raise
  rw [up_zero]
  exact sub_eq_zero.mpr (Ctx.Free.price z)

end
end Erdos366.Literal
