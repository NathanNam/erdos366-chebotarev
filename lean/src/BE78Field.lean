import BE78Select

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

/-- Every parent coefficient is the convolution of the child coefficients. -/
theorem field_join (L M : Grid β) (q : E →+* U) (x : L.key → E) (y : M.key → E) (n : ℕ) :
    fieldMap (merge L M) q n (tensor L M x y) =
      convolve n (fun j => fieldMap L q j x) (fun j => fieldMap M q j y) := by
  let f := fun i => pick (L.deg i) (L.ok i) (q (x i))
  let g := fun j => pick (M.deg j) (M.ok j) (q (y j))
  simp only [select_field]
  change ((pairs L.rows M.rows).map fun p => pick (L.deg p.1 + M.deg p.2)
       (L.ok p.1 && M.ok p.2) (q (x p.1*y p.2)) n).sum =
    convolve n (fun a => (L.rows.map fun i => f i a).sum) (fun a => (M.rows.map fun j => g j a).sum)
  rw [pairs_total,conv_left L.rows n f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [conv_right M.rows n _ g]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [map_mul]
  exact (factor_choice _ _ _ _ _ _ _).symm

theorem leaf_field (m : β → ℕ) (b : β) (q : E →+* U) (a : ℕ → E) (n : ℕ) (hn : n ≤ k) :
    fieldMap (leafGrid k m b) q n (fun i => a i.val) =
      if n < m b then q (a n) else 0 := by
  let j : Fin (k+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  have eq : ((List.finRange (k+1)).filter (fun i => decide (i.val = n))) = [j] := by
    have h : (fun i : Fin (k+1) => decide (i.val = n)) = (fun i => decide (i = j)) := by
      funext i
      simp [Fin.ext_iff,j]
    rw [h]
    rw [List.filter_eq j,List.nodup_iff_count_eq_one.mp (List.nodup_finRange _) j (List.mem_finRange _)]
    rfl
  change (((List.finRange (k+1)).filter (fun i => decide (i.val = n) && decide (i.val < m b))).map
      fun i => q (a i.val)).sum = _
  have e := congrArg (List.filter fun i : Fin (k+1) => decide (i.val < m b)) eq
  rw [List.filter_filter] at e
  simp only [Bool.and_comm] at e
  rw [e]
  by_cases h : n < m b <;> simp [h,j]

end
end Erdos366.ForestGate
