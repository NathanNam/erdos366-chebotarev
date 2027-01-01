import AN76Lift

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open Finset

variable {r : ℕ}

theorem overflow (x : ℤ) (hx : x.natAbs ≤ r) (y : ZMod (modulus r)) :
    carry x y ≠ 0 ↔
      (r:ℤ) < x - center y ∨ x - center y < -(r:ℤ) := by
  rw [cases_of_carry x hx y]
  split_ifs <;> (try unfold modulus) <;> omega

/-- The half-open end intervals include exactly the residues that cross a seam. -/
theorem count (x : ℤ) (hx : x.natAbs ≤ r) :
    #{y : ZMod (modulus r) | carry x y ≠ 0} = x.natAbs := by
  let J : Finset ℤ := if 0 ≤ x then Ico (-(r:ℤ)) (x-r) else Ioc (x+r) (r:ℤ)
  have ht (z : ℤ) : z ∈ J ↔ (z.natAbs ≤ r ∧ ((r:ℤ) < x-z ∨ x-z < -(r:ℤ))) := by
    dsimp only [J]
    split
    · rw [mem_Ico]
      omega
    · rw [mem_Ioc]
      omega
  have hj : #J = x.natAbs := by
    dsimp only [J]
    split
    · rw [Int.card_Ico]; omega
    · rw [Int.card_Ioc]; omega
  rw [← hj]
  apply card_bij (fun y _ => center y)
  · intro y hy
    have hk := (overflow x hx y).mp (mem_filter.mp hy).2
    have hh := bounded y
    exact (ht _).mpr ⟨by omega,hk⟩
  · intro a _ b _ h
    exact (residue a).symm.trans ((congrArg (Int.cast : ℤ → ZMod (modulus r)) h).trans (residue b))
  · intro z hz
    obtain ⟨h₁,h₂⟩ := (ht z).mp hz
    refine ⟨(z : ZMod (modulus r)), mem_filter.mpr ⟨mem_univ _,?_⟩,exact_center _ h₁⟩
    rw [overflow x hx,exact_center z h₁]
    exact h₂

end
end Erdos366.Carry
