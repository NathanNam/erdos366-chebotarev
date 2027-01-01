import AW78Term


namespace Erdos366.RawPacket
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {X Y ι β α : Type} [Fintype Y] [Nonempty Y] {t : Tree β Unit}
    {x : β → X → Vec ι} {a₀ : β → ℝ}
    {I : Sector} {H h S : ℝ} {A : Env X} {B : Env Y} {p : Path A B}
    {v : Y → Vec ι} {r : Design} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    {R : Type} [Ring R] [Fintype ι] [DecidableEq ι]

/-- At zero gradient, the unique old-context term price controls the
normalized quotient price on the installed shadow in both directions. -/
def Link (b : ℕ) (Γ : Ctx T P) (I : Sector) (basis : Vec ι ≃+ R)
    (x : β → X → Vec ι) (f : ∀ i, P i → X) (t : Tree β Unit)
    {Z : α → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    (Δ : Ctx T Z) (y : ∀ i, Z i → Vec ι) (h H S : ℝ) :=
  ∀ {d : α → ℝ}, Tendsto d (u : Filter α) atTop →
  ∀ {Q : Type} [Ring Q] [Finite Q] (π : R →+* Q),
    ∃ z, (∀ z', root_value Γ I basis π x f t h z' ↔ z' = z) ∧
      Asymptotic.const u (Asymptotic.st z) = z ∧
      |normalized b (rootSector t) (toll Δ (fun i a => π (basis (y i a))) h) -
         normalized b (rootSector t) z| ≤
        Erdos366.BaseChange.width ι t 1 H S / (b * (rootSector t).mass)

variable [Fintype X] [Nonempty X]

theorem link_at {b : ℕ} (hb : 0 < b) (basis : Vec ι ≃+ R)
    (a : Layout I S H (fun _ => Erdos366.QuotientTerm.coordinates basis) r x t p v)
    (b' : Same p f Γ k I S H (fun _ => Erdos366.QuotientTerm.coordinates basis) r x t v)
    (c : Launched Γ k (fun _ => 1) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (hf : Γ.Local (fun _ => A) f) (g : Supplied Γ f x t) (hz : Determines x t)
    (hh : 0 ≤ h) (hr : h * 3^depth t ≤ 3*H)
    {C : ℝ} (hu : toll Δ (fun i => v ∘ (k i).top) h ≤ Asymptotic.const u C) :
    Link b Γ I basis x f t Δ (fun i => v ∘ (k i).top) h H S := by
  intro d hd Q _ _ π
  obtain ⟨z,eq,gap⟩ := remove_shadow basis π a b' c hS hH ht hx hf g hz hh hr hd
  have cmp := image_bounds Δ h (fun i => v ∘ (k i).top) (fun _ a => π (basis a))
  exact ⟨z,eq,quote_gap hb (Asymptotic.const_st_of_nonneg cmp.1 (cmp.2.trans hu)) gap⟩

end
end Erdos366.RawPacket
