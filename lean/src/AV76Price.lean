import AV76Law
import AV76List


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

theorem term_price (a : Layout I S H F r x t p v)
    (b : Same p f Γ k I S H F r x t v) (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (hf : Γ.Local (fun _ => A) f) (g : Supplied Γ f x t)
    (z : AtZero Γ f ∨ Determines x t) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (he : h * 3^depth t ≤ 3*(s*H)) {n : ℕ} (hv : Fits v n)
    {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop) (q : Menu T P h) :
    ∃ w : Asymptotic u,
      (∀ w', Quote Γ I (rules α F n) (inputs (reduction α ι n) x f) t q w' ↔ w' = w) ∧
      |charge q Δ (fun i => (k i).run.back) (fun i => v ∘ (k i).top) - w| ≤
        error u ι t (fun _ => s) H S := by
  obtain ⟨w,hw,unique⟩ := price hd ht (supplied_inputs hx hf g (reduction α ι n))
    (rules α F n) q
  refine ⟨w,fun w' => ⟨unique w',?_⟩,?_⟩
  · rintro rfl; exact hw
  · rw [literal_eq hv q Δ _ (fun i => (k i).top)]
    exact shadow_price a b c hS hH ht hx g z hs hh he (compatible α F n) hw

end
end Erdos366.Literal
