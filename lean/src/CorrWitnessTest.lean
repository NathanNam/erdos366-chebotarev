import CorrWitnessCore

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

variable {M b : ℕ} {X : Profile ℕ}

theorem quarter_bounds (v : ℝ) :
    jumpCount 4 0 v ≤ 4*v ∧ 4*v < jumpCount 4 0 v + 1 := by
  unfold jumpCount
  rw [add_zero]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem quarter_cell (x : ℝ) (hx : 1 ≤ x) (hu : x < 192) :
    ∃ i : ℕ, i < grid.N ∧ ∀ v : ℝ, jumpCount 4 0 v = jumpCount 4 0 x →
      v ∈ Set.Ico (grid.z i) (grid.z (i+1)) := by
  have h₀ : 4 ≤ ⌊4*x+0⌋ := Int.le_floor.mpr (by norm_num; linarith only [hx])
  let i := (⌊4*x+0⌋ - 4).toNat
  have hi : (i:ℝ) = jumpCount 4 0 x - 4 := by
    have h : (i:ℤ) = ⌊4*x+0⌋ - 4 := Int.toNat_of_nonneg (sub_nonneg.mpr h₀)
    unfold jumpCount
    exact_mod_cast h
  refine ⟨i,?_,?_⟩
  · have he : (i:ℝ) < 764 := by linarith only [hi,hu,(quarter_bounds x).1]
    change i < 764
    exact_mod_cast he
  · intro v hv
    simp only [Set.mem_Ico,grid,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [hi,hv,(quarter_bounds v).1,(quarter_bounds v).2]

theorem test_same (hs : TableStep M grid X) (hb : b ∈ Ico 1 M)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (he : jumpCount 4 0 y = jumpCount 4 0 x) :
    X b y = X b x := by
  rcases lt_or_ge x 192 with h|h
  · obtain ⟨i,hi,hv⟩ := quarter_cell x hx h
    exact ((hs b hb).on_cell () i hi y (hv y he)).trans
      ((hs b hb).on_cell () i hi x (hv x rfl)).symm
  · have hz (v : ℝ) (hv : 192 ≤ v) : X b v = 0 := by
      apply (hs b hb).off_grid () v (by linarith)
      intro h'
      have h'' := h'.2
      rw [show grid.z grid.N = 192 by norm_num [grid]] at h''
      exact h''.not_ge hv
    rw [hz y (h.trans hxy),hz x h]

theorem variation_test (s : ℕ → ℝ → Prop) (hs : TableStep M grid (tableBit s))
    (hb : b ∈ Ico 1 M) : Variation (tableBit s) b := by
  have sm := small_test s hs hb
  apply Variation.of_count sm (jumpCount 4 0) 4 (jumpCount_mono (by norm_num) 0)
    (by norm_num) (by norm_num [jumpCount]) (fun v _ => (quarter_bounds v).1)
  intro x y hx hxy
  rcases jumpCount_delta (show (0:ℝ) ≤ 4 by norm_num) 0 hxy with he|he
  · rw [test_same hs hb hx hxy he,he,sub_self,sub_self,abs_zero]
  · apply le_trans _ he
    have hx' : (tableBit s b x:ℝ) ≤ 1 := by exact_mod_cast sm.1 _ (zero_lt_one.trans_le hx)
    have hy' : (tableBit s b y:ℝ) ≤ 1 := by
      exact_mod_cast sm.1 _ ((zero_lt_one.trans_le hx).trans_le hxy)
    rw [abs_le]
    constructor <;> linarith only [hx',hy',Nat.cast_nonneg (α:=ℝ) (tableBit s b x),
      Nat.cast_nonneg (α:=ℝ) (tableBit s b y)]

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms quarter_bounds
#print axioms quarter_cell
#print axioms test_same
#print axioms variation_test
