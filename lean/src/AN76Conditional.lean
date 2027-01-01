import AN76Law
import AN76Count

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open Finset

/-- The two independent fresh witnesses from the split. -/
abbrev Fresh (ι : Type) (r : ℕ) :=
  (ι → ZMod (modulus r)) × (ι → ZMod (modulus r))

variable {ι X : Type} {r : ℕ}

def vector (r : ℕ) (x : X → ι → ℤ) (w : X × Fresh ι r) : ι → ℤ :=
  fun i => carry (x w.1 i) (w.2.1 i)

variable [Fintype ι] [DecidableEq ι]

/-- Every coordinate of the first witness is uniform in the fiber over
an old assignment. The second witness and the other coordinates are free. -/
theorem split_law (j : ι) (f : ZMod (modulus r) → ℝ) :
    mean (fun yz : Fresh ι r => f (yz.1 j)) = mean f := by
  exact (first (Y := ι → ZMod (modulus r)) (fun y : ι → ZMod (modulus r) => f (y j))).trans
    (coordinate j f)

/-- Exact conditional probability, even after extending the old context.
There is no independence assumption about the old input coordinates. -/
theorem conditional (x : X → ι → ℤ) (a : X) (j : ι) (h : (x a j).natAbs ≤ r) :
    mean (fun yz : Fresh ι r => if vector r x (a,yz) j ≠ 0 then 1 else 0) =
      ((x a j).natAbs : ℝ) / modulus r := by
  unfold vector
  rw [split_law (r := r) j (fun y => if carry (x a j) y ≠ 0 then 1 else 0)]
  unfold mean
  rw [sum_boole,count _ h,ZMod.card]

theorem probability [Fintype X] (x : X → ι → ℤ) (j : ι) (h : ∀ a, (x a j).natAbs ≤ r) :
    mean (fun w : X × Fresh ι r => if vector r x w j ≠ 0 then 1 else 0) =
      mean (fun a => ((x a j).natAbs : ℝ) / modulus r) := by
  rw [product_mean]
  exact congrArg mean (funext fun a => conditional x a j (h a))

end
end Erdos366.Carry
