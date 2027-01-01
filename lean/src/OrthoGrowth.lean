import SpliceFloor

/-! A single intermediate term gives an exponential lower bound for
the nonnegative mixing polynomial. No packet realization is assumed. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

def G (n i : ℕ) (ρ : ℝ) :=
  ∑ r ∈ range (n-i+1), ((n-i).choose r : ℝ) * ((i+r).choose r : ℝ) * ρ^r

theorem G_zero (n i : ℕ) : G n i 0 = 1 := by
  unfold G
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp
  · intro r _ hr
    simp [zero_pow hr]

theorem choose_ge_power {d : ℝ} {N m : ℕ} (hd : 1 ≤ d) (h : d*m ≤ N) :
    d^m ≤ (N.choose m : ℝ) := by
  induction m generalizing N with
  | zero => simp
  | succ m ih =>
    cases N with
    | zero =>
      simp only [Nat.cast_zero,Nat.cast_succ] at h
      nlinarith [show (0:ℝ) ≤ m by positivity]
    | succ N =>
      have h' : d*m ≤ N := by
        push_cast at h
        linarith
      apply le_of_mul_le_mul_right _ (show 0 < (↑(m+1 : ℕ) : ℝ) by positivity)
      calc
        _ = (d * ↑(m+1 : ℕ)) * d^m := by rw [pow_succ]; ring
        _ ≤ (↑(N+1 : ℕ) : ℝ) * (N.choose m : ℝ) :=
          mul_le_mul h (ih h') (pow_nonneg (by linarith) _) (by positivity)
        _ = _ := by exact_mod_cast Nat.add_one_mul_choose_eq N m

theorem choose_ge_ratio {N m : ℕ} (hm : 1 ≤ m) (h : m ≤ N) :
    ((N:ℝ)/m)^m ≤ (N.choose m : ℝ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  apply choose_ge_power
  · rw [one_le_div hp]
    exact_mod_cast h
  · rw [div_mul_cancel₀ _ hp.ne']

theorem growth {d m : ℕ} {ρ : ℝ} (hd : 1 ≤ d) (hρ : 0 ≤ ρ) :
    ((d:ℝ)*(d+1)*ρ)^m ≤ G (2*d*m+2) (d*m+2) ρ := by
  have he : 2*d*m+2-(d*m+2) = d*m := by rw [mul_assoc]; omega
  have hm : m ≤ d*m := by simpa using Nat.mul_le_mul_right m hd
  have h₁ : (d:ℝ)^m ≤ ((d*m).choose m : ℝ) :=
    choose_ge_power (by exact_mod_cast hd) (by simp)
  have h₂ : ((d:ℝ)+1)^m ≤ ((d*m+2+m).choose m : ℝ) := by
    apply choose_ge_power (by linarith [Nat.cast_nonneg (α:=ℝ) d])
    push_cast
    linarith
  unfold G
  rw [he,mul_pow,mul_pow]
  refine le_trans ?_ (single_le_sum
    (f:=fun r => ((d*m).choose r : ℝ) * ((d*m+2+r).choose r : ℝ) * ρ^r)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hm)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity)

theorem growth_base {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ d : ℕ, 1 ≤ d ∧ 1 < (d:ℝ)*(d+1)*ρ ∧
      ∀ m : ℕ, ((d:ℝ)*(d+1)*ρ)^m ≤ G (2*d*m+2) (d*m+2) ρ := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ρ)
  have hd' : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hd₁ : 1 ≤ d := by exact_mod_cast hd'
  refine ⟨d,hd₁,?_,fun _ => growth hd₁ hρ.le⟩
  have hx := (div_lt_iff₀ hρ).mp hd
  exact lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (d:ℝ)]) hρ.le)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms G_zero
#print axioms choose_ge_ratio
#print axioms growth
#print axioms growth_base
