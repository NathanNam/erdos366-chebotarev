import CK11Final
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
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D W V : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {F : Ctx T D} {Ω : Ctx T W} {Ξ : Ctx T V}

variable {e : ∀ i, W i ≃ Q i × D i}

/-- The additive tap acts only on the left. The right body is
unchanged, even when the additive group itself is infinite. -/
theorem place_left (s : (Δ.prod F).Iso Ω e) {U : α → Type} (h : ℝ)
    (x : ∀ i, Q i → U i) :
    ((plusTap Δ h x).prod F).Iso
      (plusTap Ω h (fun i w => x i (e i w).1)) e := by
  refine ⟨s.env,?_⟩
  filter_upwards [s.body] with i b
  simp only [plusTap,Ctx.more_b,Ctx.prod_b,Body.comap_add,Body.comap_comap,
    Body.comap_tap] at b ⊢
  rw [b,add_right_comm]
  rfl

/-- A probe can add its own witnesses, all on the left. The current
projection to the independent factor survives the attachment. -/
theorem attach_left (s : (Δ.prod F).Iso Ω e)
    {U : α → Type} [∀ i, Finite (U i)] [∀ i, AddCommGroup (U i)]
    (p : Raw T U) (x : ∀ i, Q i → U i) :
    let e' := fun i => ((e i).prodCongr (Equiv.refl (p.Y i))).trans
      (Internal.swap3 (Q i) (D i) (p.Y i))
    ((Δ.att p x).prod F).Iso (Ω.att p (fun i w => x i (e i w).1)) e' := by
  exact (Δ.prod_att_left F p x).trans (s.att p (fun i z => x i z.1))

end
end Erdos366.DigitPrice
