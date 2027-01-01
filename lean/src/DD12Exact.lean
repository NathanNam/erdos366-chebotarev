import DD12Piece

namespace Erdos366.SingleRuns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
open scoped Classical
open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits
variable {β E : Type} [Field E] [NumberField E] {G k e : ℕ}

variable (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G)

theorem budget_diff :
    budget B.J B.P e k = budget B.J B.P e s.val + count B s := by
  rw [budget_eq,budget_eq,Erdos366.GroupOrder.cutoff,Erdos366.GroupOrder.cutoff,Erdos366.GroupOrder.stride,equal_space]
  have sum : s.val + (k-s.val) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
  unfold count
  rw [show k * (B.J.length * e) = (s.val+(k-s.val)) * (B.J.length*e) by rw [sum]]
  ring

theorem unique_position {v w : Label B s}
    (eq : position B s a v = position B s a w) : v = w := by
  have h := congrArg Fin.val eq
  rw [pos_eq,pos_eq] at h
  exact (serial B s).injective (Fin.ext (Nat.add_left_cancel h))

/-- Every omitted piece is used, with its original pair and identity,
in exactly one addition. This also handles a symbol with no suffix. -/
theorem exact_suffix (b : Pair β E × Piece)
    (mem : b ∈ active B.P (cumulative B.P B.R) e k)
    (out : b ∉ active B.P (cumulative B.P B.R) e s.val) :
    ∃! v : Label B s, member B s a v = b := by
  let d := slot B.J B.P (cumulative B.P B.R) e k a b
  have lo : startSlot B s a ≤ d.val :=
    le_of_not_gt (mt (slot_iff B.all B.he a mem (Nat.le_of_lt_succ s.isLt)).mp out)
  have hi := (slot_iff B.all B.he a mem le_rfl).mpr mem
  have bound : d.val < startSlot B s a + count B s := by
    unfold startSlot
    rw [add_assoc,add_assoc,← budget_diff]
    exact hi
  let r : Fin (count B s) := ⟨d.val - startSlot B s a,by omega⟩
  obtain ⟨v,hv⟩ := (serial B s).surjective r
  have eq : position B s a v = d := by
    apply Fin.ext
    rw [pos_eq,hv]
    exact Nat.add_sub_of_le lo
  refine ⟨v,distinct_slots B.all B.he a (in_pool B s a v) mem eq,?_⟩
  intro w hw
  apply unique_position B s a
  rw [eq,position,hw]

theorem descending {v w : Label B s}
    (lt : index B s (some v) < index B s (some w)) :
    position B s a w < position B s a v := by
  rw [Fin.lt_def,pos_eq,pos_eq]
  exact Nat.add_lt_add_left ((reverse_slots B s v w).mp lt) _

end
end Erdos366.SingleRuns
