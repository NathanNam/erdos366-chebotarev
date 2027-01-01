import AV76Heat
import AV76Law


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

variable {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {Ξ : Ctx T D}
    {l : ∀ i, D i → (k i).V} {n : ℕ}

/-- Warm leaves supply the actual integer output in any extension of
the launched context. The proof uses its approximate run directly. -/
theorem literal_supply (a : Layout I S H F r x t p v)
    (b : Same p f Γ k I S H F r x t v) (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (g : AtZero Γ f) (hs : 0 ≤ s) (hh : 0 ≤ h) (he : 0 < depth t → h ≤ s*H)
    (hv : Fits v n) (e : Δ.Ext Ξ l)
    (w : Raised Ξ (fun i => p.back ∘ (k i).top ∘ l i) x t h) :
    Ξ.At (X := fun _ => Vec ι) (fun _ => up h) (fun i => v ∘ (k i).top ∘ l i) := by
  have d := see_after a b c g e
  have run := (valid a hS hH ht hx).2.2 hs d (reduction α ι n) (rules α F n)
    (compatible α F n)
  have hot := raised_hot (reduction α ι n) (leaves_available hx d (reduction α ι n)) w
  have out := (World.has_tap.mp (common_temp ht hh he hot run)).2
  apply (same_supply Ξ h hv (fun i => (k i).top ∘ l i)).mpr
  exact reflect_tap.mp out

omit [Fintype X] [Nonempty X] in
theorem old_assignment (b : Same p f Γ k I S H F r x t v)
    (c : Launched Γ k (fun _ => s) f x t Δ)
    (hf : Γ.Local (fun _ => A) f) (g : AtZero Γ f) :
    Δ.Assigns (X := fun _ => X) (fun _ => A) (fun i => p.back ∘ (k i).top) := by
  have src : Γ.Assigns (X := fun _ => X) (fun _ => A) f := ⟨hf,g⟩
  apply (src.ext (extends_ctx b c)).congr
  filter_upwards [b] with i hi
  exact hi.1.over.symm

end
end Erdos366.Literal
