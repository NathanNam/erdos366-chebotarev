import BasisSwitch
import OwnEnd

/-! An arbitrary determinant-one substitution can serve as the initial
row change. Factor it into unipotent substitutions before taking the
symmetric power. The initial order is constant. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open SymStep Finset

theorem lower_formula (n i l : ℕ) (b : ℂ) :
    entry n i l 1 b 0 1 = ∑ h ∈ range (i+1),
      if l = h then b^(i-h)*i.choose h else 0 := by
  unfold entry
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp
  · intro k _ hk
    simp [zero_pow hk]

theorem low (n : ℕ) (b : ℂ) : Built (powerMatrix n 1 b 0 1) := by
  apply Built.lower
  · intro i j h
    rw [powerMatrix,Matrix.of_apply,lower_formula]
    apply sum_eq_zero
    intro k hk
    have h' : i.val < j.val := h
    have hu := mem_range.mp hk
    exact ite_eq_right (by omega)
  · intro i
    rw [powerMatrix,Matrix.of_apply,lower_formula,
      sum_eq_single_of_mem i.val (mem_range.mpr (Nat.lt_succ_self _))]
    · simp
    · intro k _ hk
      exact ite_eq_right (Ne.symm hk)

theorem high (n : ℕ) (c : ℂ) : Built (powerMatrix n 1 0 c 1) := by
  apply Built.upper
  · intro i j h
    exact entry_triangular n i.val j.val 1 c 1 h
  · intro i
    simp [powerMatrix,entry_diag]

theorem open_cell (n : ℕ) (a b c d : ℂ) (hd : a*d-b*c=1) (hb : b ≠ 0) :
    Built (powerMatrix n a b c d) := by
  have ht := ((high n ((d-1)/b)).product (low n b)).product (high n ((a-1)/b))
  have he : powerMatrix n 1 0 ((d-1)/b) 1 * powerMatrix n 1 b 0 1 *
      powerMatrix n 1 0 ((a-1)/b) 1 = powerMatrix n a b c d := by
    rw [powerMatrix_mul,powerMatrix_mul]
    congr 1
    all_goals field_simp
    all_goals first | ring1 | linear_combination hd
  rwa [he] at ht

theorem frame_volume (n : ℕ) (a b c d : ℂ) (hd : a*d-b*c=1) :
    Built (powerMatrix n a b c d) := by
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by intro h; simp [h] at hd
    have hx := (open_cell n a a c (c+d) (by linear_combination hd) ha).product (low n (-1))
    rw [powerMatrix_mul] at hx
    simpa using hx
  · exact open_cell n a b c d hd hb

variable {K : Type} [Field K] [NumberField K] {x y c d : K}
open Interlace GainLink.Packet
theorem mono_volume (σ : K →+* ℂ) (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    Built ((mono n x y c d g).map σ) := by
  have h := congrArg (fun z => σ (g.symm z)) hd
  simp only [map_sub,map_mul,map_one] at h
  convert frame_volume n _ _ _ _ h using 1
  ext i j
  exact entry_map σ _ _ _ _ _ _ _

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms frame_volume
#print axioms mono_volume
