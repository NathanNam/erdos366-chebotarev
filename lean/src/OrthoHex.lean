import SpliceFloor

/-! Inverse substitution cancels the hexagonal frame. The prescribed
row multipliers then cancel the binomial dual weights exactly. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open SymStep GainLink Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ} {S : Type}

def hexInv (n : ℕ) :=
  powerMatrix n (hexB 1) (-(hexB 0)) (-(hexA 0 1)) (hexA 1 0)

private theorem inverse_mul (n : ℕ) (a b c d : ℂ) (hd : a*d-b*c=1) :
    powerMatrix n d (-b) (-c) a * powerMatrix n a b c d = 1 := by
  rw [powerMatrix_mul,
      show d*a+ -b*c = 1 by linear_combination hd,
      show d*b+ -b*d = 0 by ring,
      show -c*a+a*c = 0 by ring,
      show -c*b+a*d = 1 by linear_combination hd]
  ext i j
  simp [powerMatrix,entry_one,Matrix.one_apply,Fin.ext_iff]

theorem hex_inverse (n : ℕ) :
    hexInv n * powerMatrix n (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1) = 1 := by
  apply inverse_mul
  rw [hex_det]
  norm_num

theorem corner_entry (X : Matrix (Coord n S) (Coord n S) ℂ)
    (h : ∀ i j : Fin (n+1), X (.inl i) (.inl j) =
      (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j) (i j : Fin (n+1)) :
    Inputs.idealRow (fun l => X (.inl i) l) (.inl j) =
      if i = j then (Real.exp (-gs n 0 i.val) : ℂ) else 0 := by
  change (∑ r : Fin (n+1), X (.inl i) (.inl r) *
    powerMatrix n (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1) r j) = _
  simp only [h,mul_assoc,← mul_sum]
  rw [← Matrix.mul_apply,hex_inverse,Matrix.one_apply]
  split <;> simp

theorem exp_square (i : Fin (n+1)) :
    ‖(Real.exp (-gs n 0 i.val) : ℂ)‖^2 = (n.choose i.val : ℝ) := by
  have hp : 0 < (n.choose i.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    sq,← Real.exp_add,
    show -gs n 0 i.val + -gs n 0 i.val = Real.log (n.choose i.val : ℝ) by unfold gs; ring,
    Real.exp_log hp]

theorem corner_row (X : Matrix (Coord n S) (Coord n S) ℂ)
    (h : ∀ i j : Fin (n+1), X (.inl i) (.inl j) =
      (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j) (i : Fin (n+1)) :
    (∑ j : Fin (n+1), ‖Inputs.idealRow (fun l => X (.inl i) l) (.inl j)‖^2 /
      coordWeight (.inl j : Coord n S)) = 1 := by
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [corner_entry X h,ite_eq_left rfl,exp_square]
    exact div_self (coordWeight_pos (.inl i : Coord n S)).ne'
  · intro j _ hji
    simp [corner_entry X h,Ne.symm hji]

theorem corner_sum (X : Matrix (Coord n S) (Coord n S) ℂ)
    (h : ∀ i j : Fin (n+1), X (.inl i) (.inl j) =
      (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1),
        ‖Inputs.idealRow (fun l => X (.inl i) l) (.inl j)‖^2 /
          coordWeight (.inl j : Coord n S)) = (n:ℝ)+1 := by
  simp [corner_row X h]

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms hex_inverse
#print axioms corner_entry
#print axioms corner_sum
