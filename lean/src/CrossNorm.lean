import CrossGram

/-! Scaled squared norms for every complex determinant-one frame.
The inverse column is indexed by n-i in the same polynomial. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {a b c d : ℂ}

theorem scale_sq (r : ℝ) : ‖(Real.exp r : ℂ)‖^2 = Real.exp r ^ 2 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos r).le]

theorem row_norm (hd : a*d-b*c=1) (i : Fin (n+1)) :
    (∑ j : Fin (n+1),
      ‖(Real.exp (-gs n (Real.log (twoNorm a b)) i.val) : ℂ) *
        powerMatrix n a b c d i j‖^2 / (n.choose j.val : ℝ)) =
      G n i.val (rho a b c d) := by
  let L := Real.log (twoNorm a b)
  simp only [norm_mul,mul_pow,scale_sq,mul_div_assoc,← Finset.mul_sum]
  have h := gram_row hd i
  have hs : Real.exp (-gs n L i.val)^2 * wgt n i.val L = (n.choose i.val : ℝ) :=
    price_minus L i
  apply mul_left_cancel₀ (show (n.choose i.val : ℝ) ≠ 0 by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne')
  rw [mul_left_comm, h,← mul_assoc,hs]

theorem column_norm (hd : a*d-b*c=1) (i : Fin (n+1)) :
    (∑ j : Fin (n+1),
      ‖-((Real.exp (-gs n 0 j.val) : ℂ) * powerMatrix n d (-b) (-c) a j i *
        (Real.exp (gs n (Real.log (twoNorm a b)) i.val) : ℂ))‖^2) =
      G n (n-i.val) (rho a b c d) := by
  let L := Real.log (twoNorm a b)
  have he : Real.exp (gs n L i.val)^2 * ((n.choose i.val : ℝ) *
      wgt n (n-i.val) L) = 1 := by
    unfold wgt
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)]
    exact price_dual L i
  simp only [norm_neg,norm_mul,mul_pow,exp_square,← Finset.sum_mul]
  rw [scale_sq,gram_column hd i,mul_comm,← mul_assoc (n.choose i.val : ℝ),
    ← mul_assoc,he,one_mul]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms row_norm
#print axioms column_norm
