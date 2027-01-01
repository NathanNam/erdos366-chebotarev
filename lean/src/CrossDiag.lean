import OrthoFinal

/-! Diagonal of a determinant-one Gram matrix in symmetric degree n,
computed by two triangular substitutions. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}

theorem rising (n i r : ℕ) (a c d : ℂ) (hr : r ≤ n-i) :
    entry n i (i+r) a 0 c d = a^i * (c^r*d^(n-i-r)*(n-i).choose r) := by
  unfold entry
  rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [sum_eq_single_of_mem r (mem_range.mpr (Nat.lt_succ_of_le hr))]
    · simp
    · intro k _ hk
      exact ite_eq_right (by omega)
  · intro h hh hne
    have hh' := mem_range.mp hh
    apply sum_eq_zero
    intro k _
    simp [zero_pow (show i-h ≠ 0 by omega)]

theorem falling (n i r : ℕ) (b : ℂ) :
    entry n (i+r) i 1 b 0 1 = b^r * (i+r).choose r := by
  rw [lower_formula,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl, Nat.add_sub_cancel_left,← Nat.choose_symm (show i ≤ i+r by omega),
      Nat.add_sub_cancel_left]
  · intro k _ hk
    exact ite_eq_right (Ne.symm hk)

theorem diag_formula {i : ℕ} (hi : i ≤ n)
    {a b c d : ℂ} (ha : a ≠ 0) (hd : a*d-b*c=1)
    {ρ : ℝ} (hb : b*c = (ρ:ℂ)) :
    entry n i i a b c d = a^i * a⁻¹^(n-i) * (G n i ρ : ℂ) := by
  have hx := entry_mul n i i a 0 c a⁻¹ 1 (b/a) 0 1 hi
  have he : c*(b/a)+a⁻¹ = d := by
    field_simp
    linear_combination -hd
  simp only [mul_one,mul_zero,add_zero,mul_div_cancel₀ _ ha,he] at hx
  rw [hx]
  let f := fun j => entry n i j a 0 c a⁻¹ * entry n j i 1 (b/a) 0 1
  change ∑ j ∈ range (n+1), f j = _
  have hs := sum_range_add f i (n-i+1)
  rw [show i+(n-i+1)=n+1 by omega] at hs
  have hz : ∑ j ∈ range i, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    exact mul_eq_zero_of_left (entry_triangular n i j a c a⁻¹ (mem_range.mp hj)) _
  rw [hs,hz,zero_add,G,Complex.ofReal_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro r hr
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  unfold f
  rw [rising _ _ _ _ _ _ hr',falling,div_eq_mul_inv,mul_pow]
  push_cast
  rw [← hb, mul_pow,show a⁻¹^(n-i) = a⁻¹^(n-i-r)*a⁻¹^r by
    rw [← pow_add,Nat.sub_add_cancel hr']]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms diag_formula
