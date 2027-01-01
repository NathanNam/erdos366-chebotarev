import OrthoFinal

/-! A single degree-independent mesh for all labels. The quarter steps
include every break of the reciprocal profile and every unit boundary of
the cutoff trace. The left endpoint owns every boundary value. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Interlace GainLink.Packet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

def grid : Mesh where
  N := 764
  z m := 1 + (m:ℝ)/4
  M := 8
  positive := by norm_num
  increasing := by
    intro i _ j _ h
    have he : (i:ℝ) < j := by exact_mod_cast h
    dsimp
    linarith
  covers := by norm_num

theorem grid_pos (m : ℕ) : 0 < grid.z m := by
  change 0 < (1:ℝ) + m/4
  positivity

theorem grid_cut (m : ℕ) (hm : m < grid.N) (u : ℝ)
    (hu : u ∈ Set.Ico (grid.z m) (grid.z (m+1))) :
    Trace.cut 192 u = Trace.cut 192 (grid.z m) := by
  change m < 764 at hm
  have a : 1 ≤ m/4 + 1 := by omega
  have b : m/4 + 1 < 192 := by omega
  have c : (↑(m/4 + 1 : ℕ) : ℝ) ≤ grid.z m := by
    have hl : (↑(m/4 : ℕ) : ℝ) * 4 ≤ (m:ℝ) := by exact_mod_cast Nat.div_mul_le_self m 4
    simp only [grid,Nat.cast_add,Nat.cast_one]
    linarith
  have d : grid.z (m+1) ≤ (↑(m/4 + 1 : ℕ) : ℝ) + 1 := by
    have hr : (m:ℝ)+1 ≤ (↑(m/4 : ℕ) : ℝ) * 4 + 4 := by
      exact_mod_cast (show m+1 ≤ (m/4) * 4 + 4 by omega)
    simp only [grid,Nat.cast_add,Nat.cast_one]
    linarith
  have hv := hu.2.trans_le d
  rw [Fixed.cut_cell _ _ a b (c.trans hu.1) hv, Fixed.cut_cell _ _ a b c (hu.1.trans_lt hv)]

private theorem quarter_order {u : ℝ} (h : 0 < u) :
    orderAt (1/u) = if 16 ≤ 4*u-4 then 0 else if 11 ≤ 4*u-4 then 1
      else if 1 ≤ 4*u-4 then 2 else if 0 ≤ 4*u-4 then 1 else 0 := by
  unfold orderAt
  simp only [show 1/u ≤ 1/5 ↔ 16 ≤ 4*u-4 by rw [div_le_iff₀ h]; constructor <;> intro h' <;> linarith,
      show 1/u ≤ 4/15 ↔ 11 ≤ 4*u-4 by rw [div_le_iff₀ h]; constructor <;> intro h' <;> linarith,
      show 1/u ≤ 4/5 ↔ 1 ≤ 4*u-4 by rw [div_le_iff₀ h]; constructor <;> intro h' <;> linarith,
      show 1/u ≤ 1 ↔ 0 ≤ 4*u-4 by rw [div_le_iff₀ h]; constructor <;> intro h' <;> linarith]

theorem grid_order (m : ℕ) (u : ℝ) (hu : u ∈ Set.Ico (grid.z m) (grid.z (m+1))) :
    orderAt (1/u) = orderAt (1/grid.z m) := by
  rw [quarter_order ((grid_pos m).trans_le hu.1), quarter_order (grid_pos m)]
  have h (k : ℕ) : (k:ℝ) ≤ 4*u-4 ↔ (k:ℝ) ≤ 4*grid.z m-4 := by
    constructor
    · intro hk
      have h1 := hu.2
      simp only [grid,Nat.cast_add,Nat.cast_one] at h1 ⊢
      have h2 : (k:ℝ) < (m:ℝ)+1 := by linarith
      have h3 : k < m+1 := by exact_mod_cast h2
      have h4 : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_lt_succ h3
      linarith
    · intro hk
      linarith [hu.1]
  have h0 := h 0
  have h1 := h 1
  have h11 := h 11
  have h16 := h 16
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h0 h1 h11 h16
  simp only [h16,h11,h1,h0]

private theorem spec_eq (p q : Spec) (ha : p.a = q.a) (hb : p.b = q.b) (ht : p.t = q.t) :
    p = q := by
  cases p
  cases q
  simp only at ha hb ht
  congr

variable {K : Type} [Field K] [NumberField K]

theorem grid_same (g : Aut K) (m : ℕ) (hm : m < grid.N) (u : ℝ)
    (hu : u ∈ Set.Ico (grid.z m) (grid.z (m+1))) (h : 0 < u) :
    Net.allPieces (g,⟨u,h⟩) = Net.allPieces (g,⟨grid.z m,grid_pos m⟩) :=
  spec_eq _ _ (grid_order m u hu) (grid_order m u hu) (congrArg Int.toNat (grid_cut m hm u hu))

theorem grid_off (g : Aut K) (u : ℝ) (h : 0 < u)
    (hu : u ∉ Set.Ico (grid.z 0) (grid.z grid.N)) :
    Net.allPieces (g,⟨u,h⟩) = Interlace.quiet := by
  have hf : ¬(1 ≤ u ∧ u < 192) := by
    simpa only [Set.mem_Ico,show grid.z 0 = 1 by norm_num [grid],
      show grid.z grid.N = 192 by norm_num [grid]] using hu
  have hc : Trace.cut 192 u = 0 := by
    by_contra hn
    exact hf (Trace.cut_support hn)
  have ho : orderAt (1/u) = 0 := by
    by_contra hn
    have he := (Trace.order_support h).mp hn
    exact hf ⟨he.1,he.2.trans (by norm_num)⟩
  exact spec_eq _ _ ho ho (congrArg Int.toNat hc)

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross

#print axioms grid_same
#print axioms grid_off
