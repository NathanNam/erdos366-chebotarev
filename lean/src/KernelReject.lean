import KernelItem
import KernelTwoLarge

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def bad (u : ℕ) : Bool :=
  let n := u^3-1
  decide (u=690845140450082 ∨ u=9494342272670) ||
  [2,5,7,17,103,1033,1459,6299].any (fun p : ℕ =>
    decide (p ∣ n) && decide (¬ p^2 ∣ n) && decide (Nat.Prime p))

theorem checked : exceptions.all bad = true := by decide +kernel

theorem reject {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (h : u ∈ exceptions) : False := by
  have z := List.all_eq_true.mp checked u h
  simp only [bad,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.and_eq_true,← he,Nat.add_sub_cancel] at z
  rcases z with hl|⟨p,_,⟨hd,h2⟩,hp⟩
  · exact two_large hf he hl
  · exact h2 (hf p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩))

end Kernel366
#print axioms Kernel366.checked
#print axioms Kernel366.reject
