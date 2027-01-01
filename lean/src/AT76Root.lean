import AT76Match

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

/-- The charge on the term is taken in the starting context. The actual
observation in the enlarged context is on the shadow output. This is one
bound for the joint increment of the whole menu. -/
theorem shadow_price (a : Layout I S H F r x t p v)
    (b : Same p f Γ k I S H F r x t v) (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (g : Supplied Γ f x t) (z : AtZero Γ f ∨ Determines x t)
    (hs : 0 ≤ s) (ha : 0 ≤ h) (hh : h * 3^depth t ≤ 3*(s*H))
    (hf : Compatible F φ m) {q : Menu T P h} {w : Asymptotic u}
    (hw : Quote Γ I m (inputs φ x f) t q w) :
    |bill q Δ (fun i => (k i).run.back) (output φ v k) - w| ≤
      error u ι t (fun _ => s) H S :=
  compare_price hw (extends_ctx b c) (uniform b c hS hH ht hx hs g)
    (match_shadow a b c hS hH ht hx (z.elim id (recover g)) hs ha hh hf)

theorem one_price {x y : ∀ i, P i → G i}
    (hy : (canonical Γ).At (up h) (port Γ x - port Γ y)) (a : ℝ) (ha : a ≤ h) :
    bill (h := h) [.inr ⟨a,ha⟩] Γ (fun _ => id) x =
      Γ.inc (Raw.tap (fun _ => up a)) y := by
  change Γ.inc (Raw.tap (fun _ => up a)) x + 0 = _
  rw [add_zero,tap_price hy ha]

end
end Erdos366.TapPrice
