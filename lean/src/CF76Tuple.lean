import CF76Image
namespace Erdos366.DualGate
open Erdos366.OmitGate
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

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
variable {ρ : Type} [Fintype ρ] {R : ρ → Type} [∀ b, Ring (R b)]
    {A : Type} [AddCommGroup A]

def column (R : ρ → Type) [∀ b, Ring (R b)] (b : ρ) : R b →+ (∀ c, R c) :=
  AddMonoidHom.mk' (Pi.single b) (by
    intro x y
    funext c
    by_cases h : c = b
    · subst c; simp
    · simp [Pi.single_eq_of_ne h])

theorem columns_sum (x : ∀ b, R b) : (∑ b, column R b (x b)) = x := by
  funext c
  rw [Finset.sum_apply, Finset.sum_eq_single c]
  · change (Pi.single c (x c) : ∀ b, R b) c = x c
    simp
  · intro b _ h
    exact Pi.single_eq_of_ne (Ne.symm h) _
  · simp

/-- Decode a joint additive form, summing its coordinate restrictions. -/
def collect (g : (∀ b, R b) →+ A) : (∀ b, Panel (R b) A) →+ A :=
  AddMonoidHom.mk' (fun U => ∑ b, readAt (g.comp (column R b)) (U b)) (by
    intro U V
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])

theorem collect_act (g : (∀ b, R b) →+ A) (x : ∀ b, R b) :
    collect g (fun b => act (R b) A (x b)) = g x := by
  change (∑ b, readAt (g.comp (column R b)) (act (R b) A (x b))) = g x
  simp only [read_act,AddMonoidHom.comp_apply,← map_sum,columns_sum]

end
end Erdos366.DualGate
