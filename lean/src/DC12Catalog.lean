import DC12Packing

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
variable {ι : Type} {J : List ι} {i j : ι} {f u : ι → ℕ} {e k n q r : ℕ}

def space (J : List ι) (f : ι → ℕ) := (J.map f).sum

/-- First occurrence in the list of pair blocks. Each block reserves
its full allowance even if the pattern uses fewer cuts. -/
def offset (f : ι → ℕ) (i : ι) : List ι → ℕ
  | [] => 0
  | j::js => if i=j then 0 else f j + offset f i js

def addr (J : List ι) (f : ι → ℕ) (i : ι) (q : ℕ) := offset f i J + q

theorem space_cons (j : ι) (J : List ι) (f : ι → ℕ) :
    space (j::J) f = f j + space J f := by simp [space]

theorem addr_lt (hi : i ∈ J) (hq : q < f i) : addr J f i q < space J f := by
  induction J with
  | nil => simp at hi
  | cons a as ih =>
    rw [space_cons,addr,offset]
    by_cases e : i = a
    · subst i
      rw [ite_eq_left rfl,zero_add]
      omega
    · rw [ite_eq_right e,add_assoc]
      exact Nat.add_lt_add_left (ih ((List.mem_cons.mp hi).resolve_left e)) _

theorem addr_eq (hi : i ∈ J) (hj : j ∈ J) (hq : q < f i) (hr : r < f j)
    (eq : addr J f i q = addr J f j r) : i = j ∧ q = r := by
  induction J with
  | nil => simp at hi
  | cons a as ih =>
    rw [addr,addr,offset,offset] at eq
    by_cases x : i=a <;> by_cases y : j=a
    · subst i
      subst j
      exact ⟨rfl,Nat.add_left_cancel eq⟩
    · rw [ite_eq_left x,ite_eq_right y] at eq
      rw [x] at hq
      omega
    · rw [ite_eq_right x,ite_eq_left y] at eq
      rw [y] at hr
      omega
    · rw [ite_eq_right x,ite_eq_right y,add_assoc,add_assoc] at eq
      exact ih ((List.mem_cons.mp hi).resolve_left x) ((List.mem_cons.mp hj).resolve_left y)
        (Nat.add_left_cancel eq)

theorem equal_space (J : List ι) (e : ℕ) : space J (fun _ => e) = J.length * e := by
  induction J with
  | nil => simp [space]
  | cons i is ih => rw [space_cons,ih,List.length_cons,Nat.succ_mul,add_comm]

end
end Erdos366.GroupOrder
