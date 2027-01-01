import BreakArchTest

/-! Recover any endpoint functional from finitely many jump tests. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace Ends
variable {D E : Mesh} {p q : ℝ → ℝ}

theorem point_mem {s : Finset ℝ} (h : endpoints D ⊆ s) {i : ℕ} (hi : i ≤ D.N) :
    D.z i ∈ s := h (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)

theorem point_pos {t : ℝ} (h : t ∈ endpoints D) : 0 < t := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _)
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.zero_le i))

def atom (t u : ℝ) : ℝ := if t = u then 1 else 0

theorem on_atom {s : Finset ℝ} (h : endpoints D ⊆ s) (hp : On D p)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (he : ∀ u ∈ s, jump a u - jump t u = if t = u then 1 else 0) :
    eval D p (atom t) = p a - p t := by
  rw [← test hp ha,← test hp ht]
  unfold eval atom
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hm := mem_range.mp hi
  rw [← he _ (point_mem h hm),← he _ (point_mem h hm.le)]
  ring

theorem recover {s : Finset ℝ} (h : endpoints D ⊆ s) (p f : ℝ → ℝ) :
    eval D p f = ∑ t ∈ s, f t * eval D p (atom t) := by
  have hval (u : ℝ) (hu : u ∈ s) : (∑ t ∈ s, f t * atom t u) = f u := by
    simp [atom,hu]
  unfold eval
  simp_rw [mul_sum]
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun i hi => ?_
  have hm := mem_range.mp hi
  rw [← hval _ (point_mem h hm),← hval _ (point_mem h hm.le),← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem invariant (hd : On D p) (he : On E p) (f : ℝ → ℝ) :
    eval D p f = eval E p f := by
  let s := endpoints D ∪ endpoints E
  have h : endpoints D ⊆ s := fun _ ht => mem_union.mpr (.inl ht)
  have h' : endpoints E ⊆ s := fun _ ht => mem_union.mpr (.inr ht)
  rw [recover h p f,recover h' p f]
  refine sum_congr rfl fun t ht => ?_
  have ht' : 0 < t := (mem_union.mp ht).elim point_pos point_pos
  obtain ⟨a,ha,ha'⟩ := isolate s ht'
  rw [on_atom h hd ha ht' ha',on_atom h' he ha ht' ha']

def square (D : Mesh) (p q : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :=
  eval D p (fun u => eval D q (k u))

theorem square_invariant (hd : On D p) (he : On E p) (hd' : On D q) (he' : On E q)
    (k : ℝ → ℝ → ℝ) : square D p q k = square E p q k := by
  unfold square
  rw [invariant hd he]
  simp_rw [invariant hd' he']

end Ends

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms Ends.invariant
#print axioms Ends.square_invariant
