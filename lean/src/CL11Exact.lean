import CL11List
import CL11Digits
namespace Erdos366.DigitPrice
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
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
open Erdos366.RemovalGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T P} {Ω : Ctx T Q}
    {κ β : Type} [Fintype κ] [Fintype β] {G : ℕ}
    {tag : β → Sector} {R : β → Type} [∀ l, Fintype (R l)] [∀ l, AddCommGroup (R l)]
    {t : Tree β Unit} {s C : ℝ}

/-- Charge the old list and true digit tap on both the product and
joint contexts. The same old assignment occurs in both equations. -/
def Account (κ : Type) [Fintype κ] (t : Tree β Unit) (G : ℕ) (s C : ℝ)
    (tag : β → Sector) (R : β → Type) [∀ l, Fintype (R l)] [∀ l, AddCommGroup (R l)]
    (Δ : Ctx T P) (Ω : Ctx T Q) (r : ∀ i, Q i → P i × Box κ (batch G) R) :=
  ∀ h : ℝ, 0 ≤ h →
  ∀ {Λ X : Type} [AddCommGroup X] {A : Λ → α → Type} [∀ l i, AddCommGroup (A l i)]
    (g : ∀ l i, X →+ A l i) (d : Λ → ℝ) (q : List (Request T P ⊕ Λ)) (x : ∀ i, P i → X),
    let q' := withRight q (observeDigits T κ (batch G) R h)
    let total := billOf T g d q Δ (fun _ => id) x +
      Asymptotic.const u (digitAmount κ (batch G) tag R h)
    let y := fun i => x i ∘ (Prod.fst : P i × Box κ (batch G) R → P i)
    billOf T g d q' (Δ.prod (zeroDigits T κ (batch G) tag R)) (fun _ => id) y = total ∧
    ((∀ l i, Admits (A l i)) → ∀ H : ℝ, (∀ l, d l ≤ H) →
      Rate κ t G s C (billOf T g d q' Ω r (fun i => y i ∘ r i) - total))

theorem charge_digits {r : ∀ i, Q i → P i × Box κ (batch G) R}
    (c : Charges κ t G s C (Δ.prod (zeroDigits T κ (batch G) tag R)) Ω r) :
    Account κ t G s C tag R Δ Ω r := by
  intro h hh Λ X _ A _ g d q x q' total y
  let F := zeroDigits T κ (batch G) tag R
  have e : billOf T g d q' (Δ.prod F) (fun _ => id) y = total :=
    (split_bill g d q (observeDigits T κ (batch G) R h)
      (Δ.prod F).iso_refl (fun _ => id) x).trans
      (congrArg (billOf T g d q Δ (fun _ => id) x + ·) (full_price T κ (batch G) tag R hh))
  refine ⟨e,fun ok H hd => ?_⟩
  have b := c.2.2 g ok y d hd q'
  rw [e] at b
  exact b

end
end Erdos366.DigitPrice
