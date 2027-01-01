import DilProduct

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93 Global366.PulsePNT

def VanishingShift (M : ℕ) [NeZero M] : Prop :=
  ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
    Tendsto (shiftDefect (9/8) d s) (𝓝[>] 0) (𝓝 0)

theorem fixed_shift_iff {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M) :
    FixedIdentity M ↔ VanishingShift M := by
  constructor
  · intro hf d s hg
    have h := shift_limit hm hl d s hg (b:=9/8) (by norm_num) (by norm_num)
    simpa only [hf d s hg,sub_self,mul_zero] using h
  · intro h d s hg
    have ht := shift_limit hm hl d s hg (b:=9/8) (by norm_num) (by norm_num)
    linarith [tendsto_nhds_unique ht (h d s hg)]

theorem prime_iff_shift : PrimeLimits ↔ Large VanishingShift :=
  prime_iff_fixed.trans (large_congr _ _ fixed_shift_iff)

theorem fixed_large_of_product (h : Large ProductExtension) : Large FixedIdentity := by
  obtain ⟨b,h⟩ := h
  refine ⟨max b 3,?_⟩
  intro M _ hb hm
  exact fixed_of_product hm (le_trans (le_max_right _ _) hb) (h M (le_trans (le_max_left _ _) hb) hm)

theorem prime_of_product (h : Large ProductExtension) : PrimeLimits :=
  prime_iff_fixed.mpr (fixed_large_of_product h)

theorem from_product (hc : PositiveComparison) (h : Large ProductExtension)
    (scan : Predecessors200) : ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_fixed_identity hc (fixed_large_of_product h) scan

#check strip_sum
#check fixed_of_product
#check prime_iff_shift
#check prime_of_product
#check from_product

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms VanishingShift
#print axioms fixed_shift_iff
#print axioms prime_iff_shift
#print axioms fixed_large_of_product
#print axioms prime_of_product
#print axioms from_product
