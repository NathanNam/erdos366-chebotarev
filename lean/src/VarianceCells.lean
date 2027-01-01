import CrossCover

/-! Two separated sets of reciprocal widths. Averaging the pointwise
lower bound over both intervals avoids choosing any minimizing cell. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

private def width (m : ℕ) := 1/grid.z m - 1/grid.z (m+1)

private theorem width_nonneg (m : ℕ) : 0 ≤ width m := by
  refine sub_nonneg.mpr (one_div_le_one_div_of_le (grid_pos m) ?_)
  simp only [grid,Nat.cast_add,Nat.cast_one]
  linarith

private theorem average (V : ℝ → ℝ) {l h : ℕ} (hl : l ≤ h) (w : ℝ)
    (hw : ∀ m ∈ Ico l h, w ≤ V (grid.z m)) :
    w * (1/grid.z l - 1/grid.z h) ≤ ∑ m ∈ Ico l h, V (grid.z m) * width m := by
  have ht : (∑ m ∈ Ico l h, width m) = 1/grid.z l - 1/grid.z h := by
    have hx := sum_Ico_sub (fun m => 1/grid.z m) hl
    unfold width
    simp only [sum_sub_distrib] at hx ⊢
    linarith only [hx]
  rw [← ht,mul_sum]
  exact sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right (hw m hm) (width_nonneg m))

theorem cells_floor (V : ℝ → ℝ) (r : ℝ) (hp : ∀ u, 0 ≤ V u)
    (hh : ∀ a ∈ Set.Ico (7:ℝ) 11, ∀ b ∈ Set.Ico (5:ℝ) 6, r ≤ V a + V b) :
    r/30 ≤ ∑ m ∈ range grid.N, V (grid.z m) * (1/grid.z m - 1/grid.z (m+1)) := by
  let f : ℕ → ℝ := fun m => V (grid.z m) * width m
  have hf (m : ℕ) : 0 ≤ f m := mul_nonneg (hp _) (width_nonneg m)
  let B := ∑ m ∈ Ico 16 20, f m
  have h₁ (m : ℕ) (hm : m ∈ Ico 24 40) : r - 30*B ≤ V (grid.z m) := by
    have ha : grid.z m ∈ Set.Ico (7:ℝ) 11 := by
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
      have a : (24:ℝ) ≤ m := by exact_mod_cast h₁
      have b : (m:ℝ) < 40 := by exact_mod_cast h₂
      simp only [Set.mem_Ico,grid]
      constructor <;> linarith
    have hb : (r - V (grid.z m)) * (1/grid.z 16 - 1/grid.z 20) ≤ B := by
      apply average V (by decide)
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
      have a : (16:ℝ) ≤ j := by exact_mod_cast h₁
      have b : (j:ℝ) < 20 := by exact_mod_cast h₂
      have hj' : grid.z j ∈ Set.Ico (5:ℝ) 6 := by
        simp only [Set.mem_Ico,grid]
        constructor <;> linarith
      linarith only [hh _ ha _ hj']
    rw [show grid.z 16 = 5 by norm_num [grid],show grid.z 20 = 6 by norm_num [grid]] at hb
    linarith only [hb]
  have h₂ : (r - 30*B) * (1/grid.z 24 - 1/grid.z 40) ≤ ∑ m ∈ Ico 24 40, f m :=
    average V (by decide) _ h₁
  rw [show grid.z 24 = 7 by norm_num [grid],show grid.z 40 = 11 by norm_num [grid]] at h₂
  have h₃ : 0 ≤ ∑ m ∈ Ico 24 40, f m := sum_nonneg (fun m _ => hf m)
  have h₄ : Ico 24 40 ∪ Ico 16 20 ⊆ range grid.N := by
    intro m hm
    simp only [mem_union,mem_Ico] at hm
    change m ∈ range 764
    rw [mem_range]
    omega
  have hd : Disjoint (Ico 24 40 : Finset ℕ) (Ico 16 20) := by
    rw [disjoint_left]
    intro m ha hb
    simp only [mem_Ico] at ha hb
    omega
  have h₅ := sum_le_sum_of_subset_of_nonneg (f:=f) h₄ (fun m _ _ => hf m)
  rw [sum_union hd] at h₅
  refine le_trans ?_ h₅
  change r/30 ≤ (∑ m ∈ Ico 24 40, f m) + B
  linarith only [h₂,h₃]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms cells_floor
