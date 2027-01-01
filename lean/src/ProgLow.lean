import ProgFinite

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

def low (d : Pulse M) (s : ℕ → ℝ → Prop) (v : ℝ) := pairWith M (tableBit s) (H d) v / v^2

theorem low_off (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    {v : ℝ} (hv : 0 < v) (ho : v ∉ Set.Ico (1:ℝ) 192) : low d s v = 0 := by
  have ho' : v ∉ Set.Ico (grid.z 0) (grid.z grid.N) := by
    rw [show grid.z 0 = 1 by norm_num [grid],show grid.z grid.N = 192 by norm_num [grid]]
    exact ho
  have hz (b : ℕ) (hb : b ∈ Ico 1 M) : (tableBit s b v:ℝ) * H d b v = 0 := by
    rw [(hg b hb).off_grid () _ hv ho', Nat.cast_zero,zero_mul]
  rw [low,pairWith,avg,sum_eq_zero hz,zero_div,zero_div]

theorem low_int [NeZero M] (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) {R : ℝ} (hR : 192 ≤ R) :
    IntegrableOn (low d s) (Set.Ico 1 R) ∧
    (∫ v in Set.Ico (1:ℝ) R, low d s v) = ∫ v in Set.Ico (1:ℝ) 192, low d s v := by
  constructor
  · obtain ⟨D,h0,h1,hd,_,_,hs⟩ := two_pulse_mesh hl d d hR
    subst R
    have ht := hs _ hg
    have hx := read_pulse hm hl h0 d hd
    have hy := read_test hm h0 s hg ht
    refine (oriented_int hm hd ht).congr_fun ?_ measurableSet_Ico
    intro v hv
    exact congrArg (· / v^2) (hx.orient hy hv)
  · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
      (Set.Ico_subset_Ico le_rfl hR) ?_
    rintro v ⟨hv,ho⟩
    exact low_off d s hg (zero_lt_one.trans_le hv.1) ho

#check low_int

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms low
#print axioms low_off
#print axioms low_int
