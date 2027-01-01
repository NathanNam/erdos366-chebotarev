import AbelClasses
import AbelRounding

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M b : ℕ}

theorem response_abel (hl : 2 < M) (d : Pulse M) (b : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    remainder d b x = logError M (residue d b) (hiRate d*x) -
      logError M (residue d b) (loRate d*x) - logError 1 0 (widthRate d*x) +
      Real.log M / ((M:ℝ)-1) * floorDiff d x := by
  have hN : baseN d x = ⌊widthRate d*x⌋₊ := rfl
  rw [remainder,H,log_diff (count_floor_bounds hl d (zero_lt_one.trans_le hx)).1,
    ← pole_cancel hl d hx,floorDiff,top_eq,bot_eq,hN,logError,logError,logError,
    log_one_fact,Nat.cast_one]
  ring

/-- The mean is the same for every modulus, pulse and active label. -/
theorem response_mean : ∃ K : ℝ, ∀ {M : ℕ}, M.Prime → 2 < M →
    ∀ d : Pulse M, ∀ b ∈ Ico 1 M, LogMean (remainder d b) K := by
  obtain ⟨A,hA⟩ := factorial_mean
  refine ⟨-A,?_⟩
  intro M hm hl d b hb
  obtain ⟨hj,hj'⟩ := count_index hm d hb
  obtain ⟨_,_,_,hw,hu⟩ := rate_bounds hl d
  have h := ((class_difference hl d hj hj').sub (scaled_error hA hw hu)).add
    ((floor_mean hl d).mul (Real.log M / ((M:ℝ)-1)))
  rw [mul_zero,add_zero,zero_sub] at h
  exact h.congr (fun _ hx => (response_abel hl d b hx).symm)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms response_abel
#print axioms response_mean
