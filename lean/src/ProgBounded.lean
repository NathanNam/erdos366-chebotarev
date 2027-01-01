import ProgTest
import ProgLinear
import BandOscLimit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M b : ℕ} {Y : Profile ℕ} {x y : ℝ}

def steps (x : ℝ) := jumpCount 4 0 (min x 192)

theorem steps_bounds (hx : 1 ≤ x) : 0 ≤ steps x ∧ steps x ≤ 768 := by
  have hh : 1 ≤ min x 192 := le_min hx (by norm_num)
  have ha := quarter_bounds (min x 192)
  unfold steps
  constructor <;> linarith [min_le_right x (192:ℝ)]

theorem steps_mono : Monotone steps :=
  fun _ _ h => jumpCount_mono (by norm_num) 0 (min_le_min_right _ h)

theorem steps_test {s : ℕ → ℝ → Prop} (hg : TableStep M grid (tableBit s))
    (hb : b ∈ Ico 1 M) (hx : 1 ≤ x) (hxy : x ≤ y) :
    steps x + tableSample (tableBit s) x b ≤ steps y + tableSample (tableBit s) y b := by
  have edge : grid.z grid.N = 192 := by norm_num [grid]
  have h0 (v : ℝ) (h : 192 ≤ v) : tableBit s b v = 0 := by
    apply (hg _ hb).off_grid () v (by linarith)
    exact fun hv => (h.trans_lt hv.2).ne edge.symm
  have trimY (v : ℝ) : tableBit s b (min v 192) = tableBit s b v := by
    rcases le_total v 192 with he|he
    · rw [min_eq_left he]
    · rw [min_eq_right he,h0 v he,h0 192 le_rfl]
  have h := min_le_min_right (192:ℝ) hxy
  rcases jumpCount_delta (show (0:ℝ) ≤ 4 by norm_num) 0 h with he|he
  · have h' := test_same hg hb (le_min hx (by norm_num)) h he
    rw [trimY,trimY] at h'
    simp only [steps,he,tableSample,h',le_refl]
  · have ht : (tableBit s b x:ℝ) ≤ 1 := by
      exact_mod_cast (small_test s hg hb).1 _ (zero_lt_one.trans_le hx)
    unfold steps tableSample
    linarith only [ht,he,Nat.cast_nonneg (α:=ℝ) (tableBit s b y)]

theorem column_le (hm : M.Prime) (hb : b ∈ Ico 1 M) (q : ℕ)
    {f g : ℕ → ℝ} (hfg : ∀ a ∈ Ico 1 M, f a ≤ g a) :
    column M q b f ≤ column M q b g := by
  unfold column
  split
  · exact div_le_div_of_nonneg_right (sum_le_sum hfg) (sub_nonneg.mpr (by exact_mod_cast hm.one_le))
  · rename_i hq
    exact hfg _ (back_mem hm hq hb)

theorem column_flat (hm : M.Prime) (q b : ℕ) (c : ℝ) : column M q b (fun _ => c) = c := by
  simp only [column,avg_flat hm,ite_self]

theorem column_add (M q b : ℕ) (f g : ℕ → ℝ) :
    column M q b (fun a => f a + g a) = column M q b f + column M q b g := by
  unfold column
  split
  · exact avg_plus M f g
  · rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms steps
#print axioms steps_bounds
#print axioms steps_mono
#print axioms steps_test
#print axioms column_le
#print axioms column_flat
#print axioms column_add
