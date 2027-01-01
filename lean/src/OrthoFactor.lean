import OrthoHex

/-! Split the inverse hexagonal substitution into a rational shear
and a real diagonal. No approximation of the shear is required. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset

def shift (n : ℕ) (a : K) := powerMatrix n 1 0 a 1

omit [NumberField K] in
theorem shift_cancel (n : ℕ) (a : K) : shift n (-a) * shift n a = 1 := by
  rw [shift,shift,powerMatrix_mul]
  ext i j
  simp [powerMatrix,entry_one,Matrix.one_apply,Fin.ext_iff]

omit [NumberField K] in
theorem shift_map (n : ℕ) (σ : K →+* ℂ) (a : K) : (shift n a).map σ = shift n (σ a) := by
  ext i j
  simp only [shift,powerMatrix,Matrix.map_apply,Matrix.of_apply,entry_map,map_zero,map_one]

omit [NumberField K] in
theorem shift_ok (n : ℕ) (σ : K →+* ℂ) (a : K) : Built ((shift n a).map σ) := by
  rw [shift_map]
  exact high n _

theorem hex_split (n : ℕ) :
    hexInv n =
    powerMatrix n ((hexScale:ℂ)⁻¹) 0 0 (hexScale:ℂ) * shift n (-(1/2:ℂ)) := by
  rw [hexInv,shift,powerMatrix_mul]
  simp [hexA,hexB]

theorem split_entry (i j : Fin (n+1)) :
    hexInv n i j = (((hexScale:ℂ)⁻¹)^i.val * (hexScale:ℂ)^(n-i.val)) *
      shift n (-(1/2:ℂ)) i j := by
  rw [hex_split,Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [show powerMatrix n (hexScale:ℂ)⁻¹ 0 0 hexScale i i =
        (hexScale:ℂ)⁻¹^i.val * (hexScale:ℂ)^(n-i.val) from entry_diag _ _ _ _ _]
  · intro l _ hl
    simp [powerMatrix,entry_diagonal,← Fin.ext_iff,hl.symm]

theorem price_split (i : Fin (n+1)) :
    Real.exp (-gs n (Real.log hexScale) i.val) =
      Real.exp (-gs n 0 i.val) * (hexScale⁻¹^i.val * hexScale^(n-i.val)) := by
  have he : -gs n (Real.log hexScale) i.val =
      -gs n 0 i.val + (i.val * (-Real.log hexScale) + ((n-i.val : ℕ):ℝ) * Real.log hexScale) := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    unfold gs
    ring
  rw [he,Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_neg (Real.log hexScale),Real.exp_log hexScale_pos]

theorem recombine (i j : Fin (n+1)) :
    (Real.exp (-gs n (Real.log hexScale) i.val) : ℂ) * shift n (-(1/2:ℂ)) i j =
    (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j := by
  rw [price_split,split_entry]
  push_cast
  ring

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms recombine
