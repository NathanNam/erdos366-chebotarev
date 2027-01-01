import BI78Factors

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

variable {G H : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    {x : ∀ i, Q i → G i} {y : ∀ i, Q i → H i}

/-- If y can be recovered from x, its increment cannot exceed that of x.
Both are measured in the same context at the same height. -/
theorem recover_le (Γ : Ctx T Q) (h : ℝ)
    (hs : ∀ᶠ i in u, ∀ a b, x i a = x i b → y i a = y i b) :
    charge Γ y h ≤ charge Γ x h := by
  let R : Raw T G := Raw.tap (fun _ => up h)
  let S : Raw T H := Raw.tap (fun _ => up h)
  have e : (Γ.att R x).At (fun _ => up h) (fun i p => y i p.1) :=
    (Ctx.supplies_tap.mp (Γ.supplies_att R x)).of_factors
      (hs.mono fun _ a b c => a b.1 c.1)
  have k := Γ.inc_swap R S x y
  rw [(Ctx.supplies_tap.mpr e).inc,add_zero] at k
  exact (le_add_of_nonneg_right ((Γ.att S y).inc_nonneg R (fun i p => x i p.1))).trans k.ge

theorem recode (Γ : Ctx T Q) (h : ℝ)
    (hs : ∀ i a b, x i a = x i b ↔ y i a = y i b) :
    charge Γ x h = charge Γ y h :=
  le_antisymm (recover_le Γ h (.of_forall fun i a b => (hs i a b).mpr))
    (recover_le Γ h (.of_forall fun i a b => (hs i a b).mp))

end
end Erdos366.VectorGate
