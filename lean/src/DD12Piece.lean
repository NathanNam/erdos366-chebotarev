import DD12Index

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

theorem offset_at {ι : Type} {J : List ι} (nd : J.Nodup) (n : Fin J.length) :
    offset (fun _ => e) (J.get n) J = n.val * e := by
  induction J with
  | nil => exact Fin.elim0 n
  | cons i is ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    cases n using Fin.cases with
    | zero => simp [offset]
    | succ r =>
      have ne : is.get r ≠ i := fun h => no (h ▸ List.get_mem is r)
      change offset (fun _ => e) (is.get r) (i::is) = (r.val+1)*e
      rw [offset,ite_eq_right ne,ih tail,Nat.succ_mul,add_comm]

def amount (b : Block B s) :=
  step (cumulative B.P B.R (pairOf B s b)) e (group B s b).val

theorem amount_ge (b : Block B s) : 1 ≤ amount B s b :=
  increment B.good B.hc B.ok B.he _ _ (group B s b).isLt

theorem pool_distinct (i : Pair β E) :
    (pool left width (B.P i) (cumulative B.P B.R i) e k).Nodup := by
  obtain ⟨_,_,info⟩ := full_pool B.hc (B.ok i)
  exact (info _ e k B.he (first B.good B.blank i) (increment B.good B.hc B.ok B.he i)
    k le_rfl).2.1

def startSlot := a.rev.val * widthSlots G (budget B.J B.P e k) +
    (G^2 + budget B.J B.P e s.val)

/-- The suffix begins after all the reservations for groups through s.
No unused slots remain inside this suffix. -/
theorem exists_piece (v : Label B s) :
    ∃ p : Piece, (pairOf B s v.1,p) ∈ active B.P (cumulative B.P B.R) e k ∧
      (pairOf B s v.1,p) ∉ active B.P (cumulative B.P B.R) e s.val ∧
      span p = amount B s v.1 ∧
      (slot B.J B.P (cumulative B.P B.R) e k a (pairOf B s v.1,p)).val =
        startSlot B s a + (serial B s v).val := by
  let i := pairOf B s v.1
  let g := group B s v.1
  obtain ⟨p,mem,out,w,pos⟩ := run_position B.all B.he a i (pool_distinct B i)
    g.isLt (B.enum v.2).isLt
  have le : s.val ≤ g.val := Nat.le_add_right _ _
  refine ⟨p,active_mono g.isLt mem,fun h => out (active_mono le h),w,?_⟩
  have eq : offset (fun _ => e) i B.J = v.1.2.val*e := offset_at B.nd v.1.2
  rw [pos,eq,startSlot,serial_value,budget_eq,budget_eq,budget_eq]
  unfold Erdos366.GroupOrder.cutoff Erdos366.GroupOrder.stride
  rw [equal_space]
  change _ * _ + (G^2 + (space B.J (cap B.P) +
    (s.val+v.1.1.val)*(B.J.length*e) + _ + _)) = _
  ring

def member (v : Label B s) : Pair β E × Piece :=
  (pairOf B s v.1,(exists_piece B s a v).choose)

def position (v : Label B s) := slot B.J B.P (cumulative B.P B.R) e k a (member B s a v)

theorem in_pool (v : Label B s) :
    member B s a v ∈ active B.P (cumulative B.P B.R) e k :=
  (exists_piece B s a v).choose_spec.1

theorem omitted (v : Label B s) :
    member B s a v ∉ active B.P (cumulative B.P B.R) e s.val :=
  (exists_piece B s a v).choose_spec.2.1

theorem span_eq (v : Label B s) : span (member B s a v).2 = amount B s v.1 :=
  (exists_piece B s a v).choose_spec.2.2.1

theorem pos_eq (v : Label B s) :
    (position B s a v).val = startSlot B s a + (serial B s v).val :=
  (exists_piece B s a v).choose_spec.2.2.2

end
end Erdos366.SingleRuns
