import OrthoFinal

/-! Both normalizations use the same row price, with opposite signs. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}

def rad (L : ℝ) := Real.exp (2*L)

theorem price_plus (L : ℝ) (i : Fin (n+1)) :
    Real.exp (gs n L i.val)^2 * (n.choose i.val : ℝ) =
      (rad L)^i.val * (rad L)⁻¹^(n-i.val) := by
  have h : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hp : 0 < (n.choose i.val : ℝ) := by exact_mod_cast Nat.choose_pos h
  unfold rad
  rw [sq,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_add]
  conv_lhs => rhs; rw [← Real.exp_log hp]
  rw [← Real.exp_add,Nat.cast_sub h]
  unfold gs
  congr 1
  ring

theorem price_minus (L : ℝ) (i : Fin (n+1)) :
    Real.exp (-gs n L i.val)^2 * ((rad L)^i.val * (rad L)⁻¹^(n-i.val)) =
      (n.choose i.val : ℝ) := by
  rw [← price_plus L i, Real.exp_neg, inv_pow,inv_mul_cancel_left₀ (by positivity)]

theorem price_dual (L : ℝ) (i : Fin (n+1)) :
    Real.exp (gs n L i.val)^2 * ((n.choose i.val : ℝ) *
      ((rad L)^(n-i.val) * (rad L)⁻¹^i.val)) = 1 := by
  rw [← mul_assoc,price_plus L i,inv_pow,inv_pow]
  have hn : rad L ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem rad_sq (a b c d : ℂ) (hd : a*d-b*c=1) :
    (rad (Real.log (twoNorm a b)) : ℂ) = a*conj a + b*conj b := by
  have hs : 0 < ‖a‖^2+‖b‖^2 := by
    by_cases h : a = 0
    · have hb : b ≠ 0 := by intro h'; simp [h,h'] at hd
      positivity
    · positivity
  unfold rad twoNorm
  rw [two_mul,Real.exp_add,Real.exp_log (Real.sqrt_pos.mpr hs),← sq,Real.sq_sqrt hs.le]
  push_cast
  rw [← Complex.conj_mul',← Complex.conj_mul',mul_comm (conj a),mul_comm (conj b)]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms price_minus
#print axioms price_dual
#print axioms rad_sq
