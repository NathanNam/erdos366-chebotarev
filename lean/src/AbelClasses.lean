import AbelLog
import AbelRules
import AbelScale
import AbelSaw

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M j : ℕ}

theorem class_mean (hj : 0 < j) (hj' : j < M) :
    ∃ K : ℝ, LogMean (logError M j) K := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hj.trans hj'
  obtain ⟨K,h⟩ := saw_mean (inv_pos.mpr hp) (1-(j:ℝ)/M)
  exact ⟨_,(h.const_add (1/(M:ℝ))).congr fun _ hx => (log_error_eq hj hj' hx).symm⟩

theorem factorial_mean : ∃ K : ℝ, LogMean (logError 1 0) K := by
  obtain ⟨K,h⟩ := saw_mean zero_lt_one 0
  exact ⟨_,(h.const_add 1).congr fun _ hx => (log_one_eq hx).symm⟩

theorem scaled_error {K a : ℝ} (h : LogMean (logError M j) K) (ha : 0 < a) (ha' : a ≤ 1) :
    LogMean (fun x => logError M j (a*x)) K :=
  h.scale ha ha' (fun _ hx => log_error_int M j ha hx)

theorem class_difference (hl : 2 < M) (d : Pulse M) (hj : 0 < j) (hj' : j < M) :
    LogMean (fun x => logError M j (hiRate d*x) - logError M j (loRate d*x)) 0 := by
  obtain ⟨K,h⟩ := class_mean hj hj'
  obtain ⟨hb,hab,ha,_⟩ := rate_bounds hl d
  simpa only [sub_self] using (scaled_error h (hb.trans hab) ha).sub
    (scaled_error h hb (hab.le.trans ha))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms class_mean
#print axioms factorial_mean
#print axioms scaled_error
#print axioms class_difference
