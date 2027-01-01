import AN76Lift

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false

variable {r : ℕ} {Y S : ℝ}

/-- Pick an odd modulus in the source interval with no asymptotic convention. -/
theorem odd_modulus (hY : 0 ≤ Y) (hS : Real.log 2 ≤ S) :
    ∃ r : ℕ, Real.exp (Y+S) ≤ (modulus r : ℝ) ∧ (modulus r : ℝ) ≤ 2 * Real.exp (Y+S) := by
  let N := Real.exp (Y+S)
  have hN : 2 ≤ N := by
    rw [show N = Real.exp (Y+S) from rfl,← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    exact hS.trans (le_add_of_nonneg_left hY)
  let r := ⌊(N+1)/2⌋₊
  have hl : (r:ℝ) ≤ (N+1)/2 := Nat.floor_le (by linarith)
  have hu : (N+1)/2 < (r:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨r,?_⟩
  change N ≤ (modulus r : ℝ) ∧ (modulus r : ℝ) ≤ 2 * N
  unfold modulus
  push_cast
  constructor <;> linarith

theorem fits (hS : Real.log 2 ≤ S) (hm : Real.exp (Y+S) ≤ (modulus r : ℝ))
    (x : ℤ) (hx : (x.natAbs : ℝ) ≤ Real.exp Y) :
    x.natAbs ≤ r ∧ (x.natAbs : ℝ) / modulus r ≤ Real.exp (-S) := by
  rw [Real.exp_add] at hm
  have hs : 2 ≤ Real.exp S := (Real.log_le_iff_le_exp (by norm_num)).mp hS
  constructor
  · have hi : 2*x.natAbs ≤ modulus r := by
      exact_mod_cast (show (2:ℝ)*x.natAbs ≤ modulus r from
        (mul_le_mul hs hx (by positivity) (Real.exp_pos _).le).trans ((mul_comm ..).le.trans hm))
    unfold modulus at hi
    omega
  · rw [Real.exp_neg,← one_div]
    exact (div_le_div_iff₀ (by unfold modulus; positivity) (Real.exp_pos S)).mpr
      (by rw [one_mul]; exact (mul_le_mul_of_nonneg_right hx (Real.exp_pos S).le).trans hm)

theorem lift_bound (hm : (modulus r : ℝ) ≤ 2 * Real.exp (Y+S)) (y : ZMod (modulus r)) :
    ((center y).natAbs : ℝ) ≤ Real.exp (Y+S) := by
  have h := bounded y
  have hk : (center y).natAbs ≤ r := by omega
  have hk' : ((center y).natAbs : ℝ) ≤ r := by exact_mod_cast hk
  unfold modulus at hm
  push_cast at hm
  linarith

end
end Erdos366.Carry
