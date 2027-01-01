import GramAdjoint

/-! A normalized row norm is the matching coefficient in the
symmetric substitution of F F*. The dual column uses F* F. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Finset SymStep
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ}

theorem row_identity (a b c d : ℂ) (i : Fin (n+1)) :
    (n.choose i.val : ℂ) *
      ↑(∑ j : Fin (n+1), ‖powerMatrix n a b c d i j‖^2 / (n.choose j.val : ℝ)) =
      entry n i.val i.val (a*conj a+b*conj b) (a*conj c+b*conj d)
        (c*conj a+d*conj b) (c*conj c+d*conj d) := by
  have hm := congrArg (fun M => M i i)
    (powerMatrix_mul n a b c d (conj a) (conj c) (conj b) (conj d))
  rw [← show _ = entry n i.val i.val _ _ _ _ from hm,Matrix.mul_apply]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hj : (n.choose j.val : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  rw [← Complex.conj_mul', ← mul_div_assoc, ← mul_assoc, adjoint_weight]
  field_simp

theorem column_identity (a b c d : ℂ) (i : Fin (n+1)) :
    ↑(∑ j : Fin (n+1), (n.choose j.val : ℝ) * ‖powerMatrix n a b c d j i‖^2) =
      (n.choose i.val : ℂ) *
      entry n i.val i.val (conj a*a+conj c*c) (conj a*b+conj c*d)
        (conj b*a+conj d*c) (conj b*b+conj d*d) := by
  have hm := congrArg (fun M => M i i)
    (powerMatrix_mul n (conj a) (conj c) (conj b) (conj d) a b c d)
  rw [← show _ = entry n i.val i.val _ _ _ _ from hm,Matrix.mul_apply,mul_sum]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.conj_mul', ← mul_assoc, adjoint_weight, mul_assoc]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross

#print axioms row_identity
#print axioms column_identity
