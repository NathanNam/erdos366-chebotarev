import BC78Ring

namespace Erdos366.GateExpansion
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
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}

theorem column (k a n : ℕ) :
    (List.range n).filter (fun b => decide (a+b=k)) =
    if a ≤ k ∧ k-a < n then [k-a] else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih,List.filter_cons,List.filter_nil]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega | rw [show n=k-a by omega];rfl

theorem slice (k : ℕ) (L : List ℕ) (hL : ∀ a ∈ L, a ≤ k) :
    (pairs L (List.range (k+1))).filter (fun p => decide (degree p = k)) =
    L.map (fun a => (a,k-a)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have h := ih fun i hi => hL i (List.mem_cons_of_mem _ hi)
    rw [show pairs (a::L) (List.range (k+1)) =
      (List.range (k+1)).map (fun b => (a,b)) ++ pairs L (List.range (k+1)) from rfl]
    rw [List.filter_append,h,List.filter_map]
    have eq := column k a (k+1)
    rw [ite_eq_left (show a ≤ k ∧ k-a < k+1 from ⟨ha,by omega⟩)] at eq
    change (((List.range (k+1)).filter (fun b => decide (a+b=k))).map (fun b => (a,b))) ++ _ = _
    rw [eq]
    rfl

def diagonal (d₀ d₁ k : ℕ) :=
  ((List.range (k+1)).filter (fun a => decide (a < d₀ ∧ k-a < d₁))).map (fun a => (a,k-a))

theorem diagonal_eq {V : Type} (d : Bool → V → ℕ) (v : V) (k : ℕ) :
    keepTerms degree (independentChoice d v slot) k (pairs (List.range (k+1)) (List.range (k+1))) =
      diagonal (d false v) (d true v) k := by
  have e := slice k (List.range (k+1)) (fun a ha => Nat.le_of_lt_succ (List.mem_range.mp ha))
  have eq := congrArg (List.filter (independentChoice d v slot)) e
  rw [List.filter_filter,List.filter_map] at eq
  unfold keepTerms diagonal
  conv_lhs =>
    arg 1
    ext a
    rw [Bool.and_comm]
  rw [eq]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro a _
  simp [independentChoice,slot]

end
end Erdos366.GateExpansion
