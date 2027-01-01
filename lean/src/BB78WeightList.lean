import BB78Tree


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

def singletonWeight (i j : β) : ℝ := if j = i then 1 else 0

def mergeWeight (s t : ℝ) (v w : β → ℝ) (i : β) := s * v i + t * w i

/-- Choose an equilibrium independently at every gate and accumulate shares
at the leaves. Repeated labels are added together. -/
def Route : Tree β δ → (β → ℝ) → Prop
  | .leaf _ i, w => w = singletonWeight i
  | .node J _ l r, w => ∃ s t p q, Equilibrium (rootSector l) J (rootSector r) s t ∧
      Route l p ∧ Route r q ∧ w = mergeWeight s t p q

variable [Fintype β]

def charge (w d : β → ℝ) := ∑ i, w i * d i

theorem charge_tip (d : β → ℝ) (i : β) : charge (singletonWeight i) d = d i := by
  simp [charge,singletonWeight,ite_mul]

theorem charge_merge (s t : ℝ) (p q d : β → ℝ) :
    charge (mergeWeight s t p q) d = s * charge p d + t * charge q d := by
  simp only [charge,mergeWeight,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem route_mass {w : β → ℝ} (e : Route r w) : ∑ i, w i = 1 := by
  induction r generalizing w with
  | leaf B n =>
    change w = singletonWeight n at e
    simp [e,singletonWeight]
  | node J f l r il ir =>
    obtain ⟨s,t,p,q,h,hp,hq,rfl⟩ := e
    simp only [mergeWeight,Finset.sum_add_distrib,← Finset.mul_sum,il hp,ir hq,mul_one]
    exact h.2.2.1

theorem route_translate {w : β → ℝ} (e : Route r w) (c : ℝ) (d : β → ℝ) :
    charge w (fun i => c + d i) = c + ∑ i, w i * d i := by
  simp only [charge,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,route_mass e,one_mul]

end
end Erdos366.GateHeat
