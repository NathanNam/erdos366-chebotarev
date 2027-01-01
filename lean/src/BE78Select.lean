import BE78Project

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

def pick (n : ℕ) (b : Bool) (x : U) (i : ℕ) : U :=
  if i = n then if b then x else 0 else 0

theorem select_field (L : Grid β) (q : E →+* U) (x : L.key → E) (n : ℕ) :
    fieldMap L q n x = (L.rows.map fun i => pick (L.deg i) (L.ok i) (q (x i)) n).sum := by
  change ((keepTerms L.deg L.ok n L.rows).map fun i => q (x i)).sum = _
  generalize L.rows = l
  induction l with
  | nil => simp [keepTerms]
  | cons i l ih =>
    unfold keepTerms at *
    by_cases h : n = L.deg i
    · subst n; cases e : L.ok i <;> simp [e,pick,ih]
    · simp [h,Ne.symm h,pick,ih]

theorem factor_choice (a b n : ℕ) (u v : Bool) (x y : U) :
    convolve n (pick a u x) (pick b v y) = pick (a+b) (u && v) (x*y) n := by
  let f : ℕ → U := fun i => (if u then x else 0) * pick b v y (n-i)
  have he : (fun i => pick a u x i * pick b v y (n-i)) =
      (fun i => if i = a then f i else (0:U)) := by
    funext i
    by_cases h : i = a <;> simp [h,pick,f]
  rw [convolve,he,List.sum_map_ite_eq (List.range (n+1)) f (fun _ => (0:U)) a]
  by_cases h : a ≤ n
  · have cnt := List.nodup_iff_count_eq_one.mp (List.nodup_range (n := n+1)) a
      (List.mem_range.mpr (Nat.lt_succ_of_le h))
    have e : n-a = b ↔ n = a+b := by omega
    cases u <;> cases v <;> simp [cnt,f,pick,e]
  · have hn : a ∉ List.range (n+1) := by simp; omega
    simp [List.count_eq_zero_of_not_mem hn,pick,show n ≠ a+b by omega]

theorem conv_left {ι : Type} (L : List ι) (n : ℕ) (x : ι → ℕ → U) (y : ℕ → U) :
    convolve n (fun i => (L.map fun a => x a i).sum) y =
      (L.map fun a => convolve n (x a) y).sum := by
  induction L with
  | nil => simp [convolve]
  | cons a L ih =>
    unfold convolve at *
    simp only [List.map_cons,List.sum_cons,add_mul,List.sum_map_add,ih]

theorem conv_right {ι : Type} (M : List ι) (n : ℕ) (x : ℕ → U) (y : ι → ℕ → U) :
    convolve n x (fun i => (M.map fun b => y b i).sum) =
      (M.map fun b => convolve n x (y b)).sum := by
  induction M with
  | nil => simp [convolve]
  | cons b M ih =>
    unfold convolve at *
    simp only [List.map_cons,List.sum_cons,mul_add,List.sum_map_add,ih]

end
end Erdos366.ForestGate
