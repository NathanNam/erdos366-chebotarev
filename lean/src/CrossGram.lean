import CrossScale
import CrossDiag
import GramFlip

/-! After the weighted adjoint operation the two cross norms depend
only on the diagonal length and the same squared overlap. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}

def rho (a b c d : ℂ) := ‖conj c*a+conj d*b‖^2

variable {a b c d : ℂ}

theorem determinant (hd : a*d-b*c=1) :
    (a*conj a+b*conj b)*(c*conj c+d*conj d) -
    (a*conj c+b*conj d)*(c*conj a+d*conj b)=1 := by
  calc
    _ = (a*d-b*c)*conj (a*d-b*c) := by rw [map_sub,map_mul,map_mul]; ring
    _ = _ := by rw [hd,map_one,mul_one]

theorem off (a b c d : ℂ) :
    (a*conj c+b*conj d)*(c*conj a+d*conj b) = (rho a b c d : ℂ) := by
  unfold rho
  rw [Complex.ofReal_pow,← Complex.conj_mul']
  simp only [map_add,map_mul,starRingEnd_self_apply]
  ring

theorem primary (hd : a*d-b*c=1) : a*conj a+b*conj b ≠ 0 := by
  rw [← rad_sq a b c d hd]
  exact_mod_cast (Real.exp_pos _).ne'

def wgt (n i : ℕ) (L : ℝ) := (rad L)^i * (rad L)⁻¹^(n-i)

theorem gram_row (hd : a*d-b*c=1) (i : Fin (n+1)) :
    (n.choose i.val : ℝ) *
      (∑ j : Fin (n+1), ‖powerMatrix n a b c d i j‖^2 / (n.choose j.val : ℝ)) =
      wgt n i.val (Real.log (twoNorm a b)) * G n i.val (rho a b c d) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,row_identity,
    diag_formula (Nat.le_of_lt_succ i.isLt) (primary hd) (determinant hd) (off a b c d)]
  simp only [wgt,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,rad_sq a b c d hd]

theorem gram_column (hd : a*d-b*c=1) (i : Fin (n+1)) :
    (∑ j : Fin (n+1), (n.choose j.val : ℝ) * ‖powerMatrix n d (-b) (-c) a j i‖^2) =
      (n.choose i.val : ℝ) * (wgt n (n-i.val) (Real.log (twoNorm a b)) *
        G n (n-i.val) (rho a b c d)) := by
  have hi := Nat.le_of_lt_succ i.isLt
  have ht : (a*conj a+b*conj b)*(c*conj c+d*conj d) -
      (-(c*conj a+d*conj b))*(-(a*conj c+b*conj d))=1 := by
    rw [neg_mul_neg,mul_comm (c*conj a+d*conj b)]
    exact determinant hd
  have hs : (-(c*conj a+d*conj b))*(-(a*conj c+b*conj d))=(rho a b c d : ℂ) := by
    rw [neg_mul_neg,mul_comm,off]
  apply Complex.ofReal_injective
  rw [column_identity,flip_diag hi,map_neg,map_neg,
    show -conj b * -b + conj a * a = a*conj a+b*conj b by ring,
    show -conj b * d + conj a * -c = -(c*conj a+d*conj b) by ring,
    show conj d * -b + -conj c * a = -(a*conj c+b*conj d) by ring,
    show conj d * d + -conj c * -c = c*conj c+d*conj d by ring,
    diag_formula (Nat.sub_le n i.val) (primary hd) ht hs]
  simp only [wgt,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_inv,rad_sq a b c d hd]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms gram_row
#print axioms gram_column
