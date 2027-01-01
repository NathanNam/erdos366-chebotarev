import ProgBounded

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Global366.PulsePNT Chebyshev

def weight (F : ℕ → ℝ → ℝ) (v : ℝ) :=
  ∑ q ∈ range (⌊v⌋₊+1), Λ q * F q (v/q)

def growth : ℝ := 769 * (Real.log 4 + 4)

theorem index_one {v : ℝ} {q : ℕ} (hq : q ∈ range (⌊v⌋₊+1)) (hp : q ≠ 0) : 1 ≤ v/q := by
  have hl : q ≤ ⌊v⌋₊ := Nat.le_of_lt_succ (mem_range.mp hq)
  rw [one_le_div (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))]
  exact (Nat.le_floor_iff' hp).mp hl

theorem linear_weight (F : ℕ → ℝ → ℝ)
    (hb : ∀ q x, 1 ≤ x → 0 ≤ F q x ∧ F q x ≤ 769)
    (hmono : ∀ q x y, 1 ≤ x → x ≤ y → F q x ≤ F q y) :
    LinearWeight (weight F) growth := by
  have hpos (v : ℝ) (q : ℕ) (hq : q ∈ range (⌊v⌋₊+1)) :
      0 ≤ Λ q * F q (v/q) := by
    by_cases hp : q = 0
    · simp [hp]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hb _ _ (index_one hq hp)).1
  refine ⟨by unfold growth; positivity, ?_, fun v hv => ⟨sum_nonneg (hpos v), ?_⟩⟩
  · intro x y hxy
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (f:=fun q : ℕ => Λ q * F q (y/q)) (s:=range (⌊x⌋₊+1)) (t:=range (⌊y⌋₊+1))
      (range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
      (fun q hq _ => hpos y q hq))
    apply sum_le_sum
    intro q hq
    by_cases hp : q = 0
    · simp [hp]
    exact mul_le_mul_of_nonneg_left (hmono _ _ _ (index_one hq hp)
      (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg _))) ArithmeticFunction.vonMangoldt_nonneg
  · calc
      _ ≤ 769 * ψ v := by
        rw [psi_eq_sum_Icc,← Nat.range_succ_eq_Icc_zero,mul_sum]
        apply sum_le_sum
        intro q hq
        by_cases hp : q = 0
        · simp [hp]
        rw [mul_comm (769:ℝ)]
        exact mul_le_mul_of_nonneg_left (hb q _ (index_one hq hp)).2
          ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ _ := by
        rw [growth,mul_assoc]
        exact mul_le_mul_of_nonneg_left (linear_psi.2.2 v hv).2 (by norm_num)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms weight
#print axioms growth
#print axioms index_one
#print axioms linear_weight
