import BJ78Fields
import BJ78Lift

namespace Erdos366.BinaryGate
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

open Erdos366.ForestGate
variable {F : Type} [Field F] {n : ℕ}

def atIndex (x : Vec n F) (j : ℕ) := if h : j < n then x ⟨j,h⟩ else 0

theorem diag_entry (x y : Vec n F) (k : ℕ) (i : Fin n) :
    (∑ j : Fin n, if i.val + j.val = k then x i * y j else 0) =
      (if i.val ≤ k then x i * atIndex y (k-i.val) else 0) := by
  by_cases a : i.val ≤ k
  · rw [ite_eq_left a]
    by_cases b : k-i.val < n
    · let p : Fin n := ⟨k-i.val,b⟩
      rw [Finset.sum_eq_single p]
      · simp [p,atIndex,b,Nat.add_sub_of_le a]
      · intro j _ ne
        exact ite_eq_right fun e => ne (Fin.ext (by dsimp [p]; omega))
      · simp
    · rw [Finset.sum_eq_zero,atIndex,dite_eq_right b,mul_zero]
      intro j _
      exact ite_eq_right (by omega)
  · rw [ite_eq_right a]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- The list sum from the field block is the diagonal sum used by Segre.
The equality holds for every coefficient, even beyond the padded end. -/
theorem diag_sum (x y : Vec n F) (k : ℕ) :
    convolve k (atIndex x) (atIndex y) = Segre.coeff (pack n F (x,y)) k := by
  let t := fun i => if i ≤ k then atIndex x i * atIndex y (k-i) else 0
  have left : convolve k (atIndex x) (atIndex y) = ∑ i ∈ Finset.range (k+1), t i := by
    unfold convolve
    rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range]
    apply Finset.sum_congr rfl
    intro i hi
    exact (ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm
  have right : Segre.coeff (pack n F (x,y)) k = ∑ i ∈ Finset.range n, t i := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j : Fin n, if i.val + j.val = k then x i * y j else 0) = t i.val
    rw [diag_entry]
    simp only [t,atIndex,dite_eq_left i.isLt]
  rw [left,right]
  rcases le_total (k+1) n with l|l
  · apply Finset.sum_subset (Finset.range_mono l)
    intro i _ h
    simp only [Finset.mem_range] at h
    exact ite_eq_right (by omega)
  · symm
    apply Finset.sum_subset (Finset.range_mono l)
    intro i _ h
    simp only [Finset.mem_range] at h
    simp [t,atIndex,h]

end
end Erdos366.BinaryGate
