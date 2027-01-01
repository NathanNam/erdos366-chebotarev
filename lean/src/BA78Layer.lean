import BA78Fiber


namespace Erdos366.MatchCarry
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

/-- The data for the last layer. Typically cut is reduction modulo T
and scale is multiplication by T^j modulo T^(j+1). -/
structure LastDigit (R K : Type) [AddCommGroup R] [AddCommGroup K] where
  cut : R →+ K
  scale : R →+ R
  lift : K → R
  section_cut : Function.RightInverse lift cut
  kill : ∀ x, scale x = 0 ↔ cut x = 0

variable {R K : Type} [AddCommGroup R] [AddCommGroup K]

theorem factor_cut (d : LastDigit R K) (x y : R) :
    d.scale x = d.scale y ↔ d.cut x = d.cut y := by
  simpa only [map_sub,sub_eq_zero] using d.kill (x-y)

def top_digit (d : LastDigit R K) : K →+ R where
  toFun y := d.scale (d.lift y)
  map_zero' := (d.kill _).mpr (d.section_cut 0)
  map_add' x y := by
    rw [← map_add,factor_cut,map_add,d.section_cut,d.section_cut,d.section_cut]

theorem top_injective (d : LastDigit R K) : Function.Injective (top_digit d) := by
  intro x y h
  have e := (factor_cut d _ _).mp h
  rwa [d.section_cut,d.section_cut] at e

theorem top_lift (d : LastDigit R K) (x : R) :
    top_digit d (d.cut x) = d.scale x :=
  (factor_cut d _ _).mpr (d.section_cut _)

theorem top_sum (d : LastDigit R K) (l : List R) :
    top_digit d (l.map d.cut).sum = (l.map d.scale).sum := by
  induction l with
  | nil => exact map_zero _
  | cons x l ih => simp only [List.map_cons,List.sum_cons,map_add,top_lift,ih]

end
end Erdos366.MatchCarry
