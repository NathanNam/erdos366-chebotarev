import DC12Code
import DC12Level

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
variable {ι : Type} {J : List ι} {i j : ι} {f u : ι → ℕ} {e k n q r : ℕ}

theorem space_shift (J : List ι) (f : ι → ℕ) (v : ℕ) :
    space J (fun i => f i+v) = space J f + J.length*v := by
  induction J with
  | nil => simp [space]
  | cons a as ih =>
    rw [space_cons,space_cons,ih,List.length_cons,Nat.succ_mul]
    omega

theorem cutoff_eq (J : List ι) (f : ι → ℕ) (e n : ℕ) :
    cutoff J f e n = space J (fun i => f i+n*e) := by
  rw [cutoff,stride,equal_space,space_shift]
  ring

theorem growth (G F : ℕ) (hg : 0 < G) : size G F ≤ (1+F)*G^3 := by
  have h : 1 ≤ G^2 := Nat.pow_pos hg
  calc
    size G F = G^3 + G*F := by unfold size widthSlots; ring
    _ ≤ G^3 + G*F*G^2 := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h) _
    _ = _ := by ring

end
end Erdos366.GroupOrder
