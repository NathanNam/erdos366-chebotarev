import AW78Scale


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

variable {X Y ι β α : Type} [Fintype Y] [Nonempty Y] {t : Tree β Unit} {x : β → X → Vec ι} {a₀ : β → ℝ}
    {I : Sector} {H h S : ℝ} {A : Env X} {B : Env Y} {p : Path A B}
    {v : Y → Vec ι} {r : Design} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    {R Q : Type} [Ring R] [Ring Q] [Finite Q]

def one_tap (T : Series u) (P : α → Type) (h : ℝ) : Menu T P h :=
  [.inr ⟨h,le_rfl⟩]

def root_value (Γ : Ctx T P) (I : Sector) (basis : Vec ι ≃+ R)
    (π : R →+* Q) (x : β → X → Vec ι) (f : ∀ i, P i → X)
    (t : Tree β Unit) (h : ℝ) (z : Asymptotic u) :=
  Quote Γ I (fun (_ : Unit) _ => (AddMonoidHom.mul : Q →+ Q →+ Q))
    (inputs (reduced basis (fun _ => π)) x f) t (one_tap T P h) z

omit [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] in
theorem one_bill {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Λ : Ctx T D) (j : ∀ i, D i → P i) (y : ∀ i, D i → Q) (h : ℝ) :
    bill (G := fun _ => Q) (one_tap T P h) Λ j y = toll Λ y h := by
  rw [← finite_charge]
  simp only [one_tap,Erdos366.Literal.charge,toll,add_zero]

variable [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]

/-- Replace the quotient reading by its term price in the context before
installation, on precisely the same copy and at background scale one. -/
theorem remove_shadow (basis : Vec ι ≃+ R) (π : R →+* Q)
    (a : Layout I S H (fun _ => Erdos366.QuotientTerm.coordinates basis) r x t p v)
    (b : Same p f Γ k I S H (fun _ => Erdos366.QuotientTerm.coordinates basis) r x t v)
    (c : Launched Γ k (fun _ => 1) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (hf : Γ.Local (fun _ => A) f) (g : Supplied Γ f x t) (hz : Determines x t)
    (hh : 0 ≤ h) (hr : h * 3^depth t ≤ 3*H)
    {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop) :
    ∃ z, (∀ z', root_value Γ I basis π x f t h z' ↔ z' = z) ∧
      |toll Δ (fun i a => π (basis (v ((k i).top a)))) h - z| ≤
        Asymptotic.const u (Erdos366.BaseChange.width ι t 1 H S) := by
  let φ := reduced basis (α := α) (fun _ => π)
  let m : Unit → ∀ _ : α, Q →+ Q →+ Q := fun _ _ => AddMonoidHom.mul
  obtain ⟨z,hz',hu⟩ := price hd ht (supplied_inputs hx hf g φ) m (one_tap T P h)
  refine ⟨z,fun z' => ⟨hu z',?_⟩,?_⟩
  · rintro rfl
    exact hz'
  · have hc := shadow_price a b c hS hH ht hx g (.inr hz) zero_le_one hh
      (by simpa using hr) (ring_rule basis (fun _ => π)) hz'
    rw [one_bill] at hc
    exact hc

end
end Erdos366.RawPacket
