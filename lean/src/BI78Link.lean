import BI78Bill

namespace Erdos366.VectorGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
variable {P Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T Q} {j : ∀ i, Q i → P i}
    {B : Type} {X : B → α → Type}
    [∀ k i, Finite (X k i)] [∀ k i, AddCommGroup (X k i)]
    {h : ℝ}

open Erdos366.TapPrice (FreePath preserved ticket)
variable [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {G H : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]

/-- Recovery on a common evaluation, up to relabelling. The path on
either side may use additional supplied attachments. No price is specified. -/
def Covers (Λ : Ctx T P) (x : ∀ i, P i → G i) (Γ : Ctx T Q) (y : ∀ i, Q i → H i) :=
  ∃ (A D : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (_ : ∀ i, Finite (D i)) (_ : ∀ i, Nonempty (D i))
      (Δ : Ctx T A) (Ξ : Ctx T D) (j : ∀ i, A i → P i) (k : ∀ i, D i → Q i)
      (a b : Asymptotic u) (e : ∀ i, D i ≃ A i),
    FreePath Λ Δ j a ∧ FreePath Γ Ξ k b ∧ Δ.Iso Ξ e ∧
    ∀ᶠ i in u, ∀ r s, x i (j i (e i r)) = x i (j i (e i s)) →
      y i (k i r) = y i (k i s)

theorem Covers.le {Λ : Ctx T P} {x : ∀ i, P i → G i} {y : ∀ i, Q i → H i}
    (r : Covers Λ x Γ y) (h : ℝ) : charge Γ y h ≤ charge Λ x h := by
  obtain ⟨A,D,_,_,_,_,Δ,Ξ,j,k,a,b,e,l,t,iso,g⟩ := r
  have hx : charge Δ (fun i => x i ∘ j i) h = charge Λ x h :=
    preserved l (ticket T x h)
  have hy : charge Ξ (fun i => y i ∘ k i) h = charge Γ y h :=
    preserved t (ticket T y h)
  have hu : charge Ξ (fun i r => x i (j i (e i r))) h = charge Δ (fun i => x i ∘ j i) h :=
    iso.inc (Raw.tap (fun _ => up h)) (fun i => x i ∘ j i)
  rw [← hx, ← hy, ← hu]
  exact recover_le Ξ h g

end
end Erdos366.VectorGate
