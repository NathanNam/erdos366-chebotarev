import BE78Shape

namespace Erdos366.ForestGate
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {β E U : Type} [CommRing E] [Field U] {k : ℕ}

def tensor (L M : Grid β) (x : L.key → E) (y : M.key → E) : (merge L M).key → E :=
  fun p => x p.1 * y p.2

def ringMap (L : Grid β) (t : E) : (L.key → E) →+ E where
  toFun x := (L.rows.map fun i => t^L.deg i * x i).sum
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,mul_add,List.sum_map_add]

def fieldMap (L : Grid β) (q : E →+* U) (n : ℕ) : (L.key → E) →+ U where
  toFun x := ((keepTerms L.deg L.ok n L.rows).map fun i => q (x i)).sum
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,map_add,List.sum_map_add]

theorem ring_join (L M : Grid β) (t : E) (x : L.key → E) (y : M.key → E) :
    ringMap (merge L M) t (tensor L M x y) = ringMap L t x * ringMap M t y := by
  change ((pairs L.rows M.rows).map fun p =>
    t^(L.deg p.1 + M.deg p.2) * (x p.1 * y p.2)).sum =
      (L.rows.map fun i => t^L.deg i * x i).sum * (M.rows.map fun j => t^M.deg j * y j).sum
  rw [pairs_total,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [pow_add]
  ring

def convolve (n : ℕ) (x y : ℕ → U) :=
  ((List.range (n+1)).map fun i => x i * y (n-i)).sum

theorem carry (L : Grid β) {q : E →+* U} {t : E} (sur : Function.Surjective q)
    (md : ∀ x, q x = 0 ↔ t ∣ x) (last : t^k ≠ 0) (zero : t^(k+1) = 0) (x : L.key → E) :
    ringMap L t x - top_digit (truncation q sur md last zero) (fieldMap L q k x) =
      ((offTerms L.deg L.ok k L.rows).map fun i => t^L.deg i * x i).sum := by
  rw [sub_eq_iff_eq_add]
  have h := top_sum (truncation q sur md last zero) ((keepTerms L.deg L.ok k L.rows).map x)
  rw [List.map_map,List.map_map] at h
  exact (split_terms zero L.deg L.ok L.rows x).trans (congrArg
    (fun y => ((offTerms L.deg L.ok k L.rows).map fun i => t^L.deg i * x i).sum + y) h.symm)

end
end Erdos366.ForestGate
