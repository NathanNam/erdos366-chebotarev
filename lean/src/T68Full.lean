import T68FullPieces

namespace Erdos366.Tile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter MeasureTheory
open OAI.NumberTheory.Beal.Profile
open Erdos366.Columns Erdos366.Sep

variable {q : ℝ} {b c : Set ℝ}

/-- The mass of a full simple band is invariant under changing orbit
representatives, even if the band has infinitely many components. -/
theorem full_measure (hq : 1 < q) (hb : IsBand b) (hi : SimpleBand q b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, q^i*z ∈ b) :
    logHaar b = logHaar (Ico 1 q) := by
  rw [full_pieces hb.measurable measurableSet_Ico (base_simple hq) (full_Ico hq),
    full_pieces measurableSet_Ico hb.measurable hi hu,← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro i
  have hp := zpow_pos (zero_lt_one.trans hq) i
  rw [← logHaar_preimage_mul hp]
  congr 1
  ext z
  simp only [mem_preimage,mem_inter_iff,Equiv.neg_apply,zpow_neg,
    inv_mul_cancel_left₀ hp.ne',and_comm]

theorem full_mass (hq : 1 < q) (hb : IsBand b) (hi : SimpleBand q b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, q^i*z ∈ b) :
    logHaar.real b = Real.log q := by
  have h : logHaar.real b = logHaar.real (Ico 1 q) :=
    congrArg ENNReal.toReal (full_measure hq hb hi hu)
  rw [h,logHaar_real_Ico zero_lt_one hq.le,Real.log_one,sub_zero]

theorem full_integral (hq : 1 < q) (hb : IsBand b) (hi : SimpleBand q b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, q^i*z ∈ b) (t : ℝ) :
    (∫ _ in b, t ∂logHaar) = t * Real.log q := by
  rw [setIntegral_const,full_mass hq hb hi hu,smul_eq_mul,mul_comm]

end
end Erdos366.Tile
