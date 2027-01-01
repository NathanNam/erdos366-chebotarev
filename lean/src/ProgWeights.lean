import ProgGrowth

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Global366.PulsePNT

variable {M b : ℕ}

def carrier := weight (fun _ => steps)

def upper (M : ℕ) (Y : Profile ℕ) (b : ℕ) := weight
  (fun q x => column M q b (fun a => steps x + tableSample Y x a))

theorem carrier_bound : LinearWeight carrier growth := by
  apply linear_weight
  · intro q x hx
    exact ⟨(steps_bounds hx).1, (steps_bounds hx).2.trans (by norm_num)⟩
  · intro q x y _ hxy
    exact steps_mono hxy

theorem upper_bound (hm : M.Prime) (hb : b ∈ Ico 1 M)
    {s : ℕ → ℝ → Prop} (hg : TableStep M grid (tableBit s)) :
    LinearWeight (upper M (tableBit s) b) growth := by
  apply linear_weight
  · intro q x hx
    constructor
    · rw [← column_flat hm q b 0]
      apply column_le hm hb
      intro a ha
      exact add_nonneg (steps_bounds hx).1 (Nat.cast_nonneg _)
    · rw [← column_flat hm q b 769]
      apply column_le hm hb
      intro a ha
      have ht : (tableBit s a x:ℝ) ≤ 1 := by
        exact_mod_cast (small_test s hg ha).1 _ (zero_lt_one.trans_le hx)
      unfold tableSample
      linarith only [ht,(steps_bounds hx).2]
  · intro q x y hx hxy
    exact column_le hm hb q (fun a ha => steps_test hg ha hx hxy)

theorem upper_eq (hm : M.Prime) (Y : Profile ℕ) (b : ℕ) (v : ℝ) :
    upper M Y b v = carrier v + mangoldtResponse M Y b v := by
  simp only [upper,weight,carrier,mangoldtResponse,column_add,column_flat hm,mul_add,sum_add_distrib]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms carrier
#print axioms upper
#print axioms carrier_bound
#print axioms upper_bound
#print axioms upper_eq
