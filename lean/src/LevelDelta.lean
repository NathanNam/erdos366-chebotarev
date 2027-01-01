import LevelStage

/-! Total change in the orders of one side of each exchange. -/
namespace Global366.LevelClip
open Finset SlotEnergy.Component SlotEnergy.Component.Interlace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {n j m L H : ℕ} {p q : Spec}

def strip (m h : ℕ) : ℝ := h*(2*(m:ℝ)+1-h)/2

theorem ramp_sum (m : ℕ) :
    (∑ i ∈ range m, ((i:ℝ)+1)) = (m:ℝ)*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem strip_sum (hm : H ≤ m) :
    (∑ i ∈ range m, ((min (i+1) H : ℕ):ℝ)) = strip m H := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_range_add]
  have he : (∑ i ∈ range H, ((min (i+1) H : ℕ):ℝ)) = (H:ℝ)*(H+1)/2 := by
    refine Eq.trans ?_ (ramp_sum H)
    exact sum_congr rfl fun i hi => by rw [min_eq_left (mem_range.mp hi : i+1 ≤ H),Nat.cast_add,Nat.cast_one]
  rw [he]
  have le (i : ℕ) : H ≤ H+i+1 := by omega
  simp only [min_eq_right (le _), sum_const, card_range, nsmul_eq_mul,strip,Nat.cast_add]
  ring

theorem split_list (he : Even n) (f : Fin (n+1) → ℝ) :
    (∑ i, f i) = f (downIndex n 0) +
      (∑ i : Fin (n/2), f (downIndex n (i.val+1))) +
      (∑ i : Fin (n/2), f (upIndex n (i.val+1) i.isLt)) := by
  let F (d : ℕ) := f ⟨min d n, by omega⟩
  have h : (∑ i, f i) = ∑ i ∈ range (n+1), F i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => congrArg f ?_
    apply Fin.ext
    exact (min_eq_left (show i.val ≤ n by omega)).symm
  have hh : n+1 = n/2+1+n/2 := by obtain ⟨r,rfl⟩ := he; omega
  rw [h,hh,sum_range_add,sum_range_succ,← sum_range_reflect F (n/2),
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range _ (n/2),add_comm _ (F (n/2))]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg f ?_) ?_) ?_
  · apply Fin.ext
    simp [downIndex]; omega
  · refine sum_congr rfl fun i _ => congrArg f ?_
    apply Fin.ext
    dsimp [downIndex]
    omega
  · refine sum_congr rfl fun i _ => congrArg f ?_
    apply Fin.ext
    dsimp [upIndex]
    omega

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms ramp_sum
#print axioms strip_sum
#print axioms split_list
