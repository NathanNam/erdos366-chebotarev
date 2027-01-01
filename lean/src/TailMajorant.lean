import TailDom
import TailKernel
import TailResponse

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem mean_abs (hm : M.Prime) (f : ℕ → ℝ) {C : ℝ}
    (h : ∀ i ∈ Ico 1 M, |f i| ≤ C) : |avg M f| ≤ C := by
  have hd : 0 ≤ (M:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm.one_le)
  refine le_trans ?_ (avg_flat hm C).le
  rw [avg,avg,abs_div,abs_of_nonneg hd]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)) hd

theorem pair_bound (hm : M.Prime) (hl : 2 < M) (d e : Pulse M)
    {v : ℝ} (hv : 1 ≤ v) :
    |pairWith M (fullPulse e) (remainder d) v| ≤ 3*Real.log v+3 := by
  apply mean_abs hm
  intro b hb
  have he : (fullPulse e b v:ℝ) ≤ 1 := by
    exact_mod_cast (small_pulse e b).1 v (zero_lt_one.trans_le hv)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (response_error hm hl d hb hv)

theorem kernel_bound (hm : M.Prime) (hl : 2 < M) (d e : Pulse M)
    {v : ℝ} (hv : 1 ≤ v) : |centeredPair d e v| ≤ envelope v := by
  rw [centeredPair,abs_div,abs_div,abs_of_nonneg (sq_nonneg v),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := (abs_add_le _ _).trans (add_le_add (pair_bound hm hl d e hv) (pair_bound hm hl e d hv))
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (sq_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold envelope; ring)

theorem pair_tail [NeZero M] (hm : M.Prime) (hl : 2 < M) (d e : Pulse M) :
    IntegrableOn (centeredPair d e) (Set.Ioi 1) ∧
    ∀ R : ℝ, 1 ≤ R →
    |(∫ v in Set.Ioi 1, centeredPair d e v) - (∫ v in Set.Ico 1 R, centeredPair d e v)| ≤
      (3*Real.log R+6)/R :=
  integrate_envelope _ (fun _ hR => (kernel_cut hm hl d e hR).1)
    (fun _ hv => kernel_bound hm hl d e hv)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms mean_abs
#print axioms pair_bound
#print axioms kernel_bound
#print axioms pair_tail
