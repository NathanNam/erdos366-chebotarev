import BB78WeightList


namespace Erdos366.GateHeat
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
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift
open Erdos366.MatchCarry

variable {β δ : Type} {I : Sector} {r : Tree β δ}
variable [Fintype β]

theorem route_lower (o : Situated I r) {w : β → ℝ} (e : Route r w) (d : β → ℝ) :
    treeLevel d r ≤ charge w d := by
  induction r generalizing w with
  | leaf B n =>
    change w = singletonWeight n at e
    rw [e,charge_tip,treeLevel]
  | node J f l r il ir =>
    obtain ⟨s,t,p,q,h,hp,hq,rfl⟩ := e
    rw [treeLevel,charge_merge]
    exact (heat_le o.2.1 _ _ h).trans (add_le_add
      (mul_le_mul_of_nonneg_left (il o.2.2.1 hp) h.1)
      (mul_le_mul_of_nonneg_left (ir o.2.2.2 hq) h.2.1))

theorem minimizing (o : Situated I r) (d : β → ℝ) :
    ∃ w, Route r w ∧ charge w d = treeLevel d r := by
  induction r with
  | leaf B n => exact ⟨singletonWeight n,rfl,charge_tip d n⟩
  | node J f l r il ir =>
    obtain ⟨p,hp,ep⟩ := il o.2.2.1
    obtain ⟨q,hq,eq⟩ := ir o.2.2.2
    obtain ⟨s,t,h,y⟩ := (certify o.2.1 (treeLevel d l) (treeLevel d r)).1
    refine ⟨_,⟨s,t,p,q,h,hp,hq,rfl⟩,?_⟩
    rw [charge_merge,ep,eq,treeLevel]
    exact y

theorem route_min (o : Situated I r) (d : β → ℝ) :
    IsLeast {z | ∃ w, Route r w ∧ charge w d = z} (treeLevel d r) := by
  refine ⟨minimizing o d,?_⟩
  rintro _ ⟨w,p,rfl⟩
  exact route_lower o p d

def lowerWeight (r : Tree β δ) (i : β) := treeLevel (singletonWeight i) r

def upperWeight (r : Tree β δ) (i : β) := -treeLevel (fun j => -singletonWeight i j) r

theorem interval (o : Situated I r) {w : β → ℝ} (e : Route r w) (i : β) :
    lowerWeight r i ≤ w i ∧ w i ≤ upperWeight r i := by
  have l := route_lower o e (singletonWeight i)
  have h := route_lower o e (fun j => -singletonWeight i j)
  have a : charge w (singletonWeight i) = w i := by simp [charge,singletonWeight,mul_ite]
  have b : charge w (fun j => -singletonWeight i j) = -w i := by
    simp [charge,singletonWeight,mul_ite]
  rw [a] at l
  rw [b] at h
  exact ⟨l,le_neg.mpr h⟩

end
end Erdos366.GateHeat
