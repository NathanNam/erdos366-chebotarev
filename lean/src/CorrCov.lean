import PulseSpectrum
import CorrLogGrid
import CorrCellsFreq

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

def zeroCov (M : ℕ) (X Y : Profile ℕ) :=
  (Real.log M / 2) * (avg M (fun a => physical X Y a a 1) -
    avg M (fun a => avg M (fun b => physical X Y a b 1)))

theorem cov_average (f : ℕ → ℝ → ℝ) (y : ℕ → ℝ)
    (h : ∀ a ∈ Ico 1 M, IntegrableOn (f a) (Set.Ioi (0:ℝ)) ∧
      (∫ v in Set.Ioi (0:ℝ), f a v) = y a) :
    IntegrableOn (fun v => avg M (fun a => f a v)) (Set.Ioi (0:ℝ)) ∧
      (∫ v in Set.Ioi (0:ℝ), avg M (fun a => f a v)) = avg M y := by
  have hi (a : ℕ) (ha : a ∈ Ico 1 M) := (h a ha).1
  unfold avg
  constructor
  · exact (integrable_finsetSum _ hi).div_const ((M:ℝ)-1)
  · rw [integral_div,integral_finsetSum _ hi]
    exact congrArg (fun q : ℝ => q / ((M:ℝ)-1))
      (sum_congr rfl fun a ha => (h a ha).2)

theorem cov_rearrange (M : ℕ) (x y : ℕ → ℝ) (d : ℝ) :
    (avg M (fun a => x a * y a) - avg M x * avg M y) / d =
      avg M (fun a => x a * y a / d) - avg M (fun a => avg M (fun b => x a * y b / d)) := by
  simp only [avg, ← sum_div, ← mul_sum, ← sum_mul]
  ring

theorem physical_one (hx : TableStep M D X) (hy : TableStep M D Y)
    (a b : ℕ) (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) :
    IntegrableOn (fun v : ℝ => (X a v:ℝ) * (Y b v:ℝ) / v^2) (Set.Ioi (0:ℝ)) ∧
      (∫ v in Set.Ioi (0:ℝ), (X a v:ℝ) * (Y b v:ℝ) / v^2) = physical X Y a b 1 := by
  constructor
  · simpa only [one_mul] using corr_freq_integrable hx hy ha hb zero_lt_one
  · have he := (corr_freq hx hy ha hb zero_lt_one).symm.trans (corr_table hx hy ha hb zero_lt_one)
    simpa only [one_mul, physical] using he

theorem cov_eq (hx : TableStep M D X) (hy : TableStep M D Y) :
    covPart M X Y = zeroCov M X Y := by
  let h := fun (a b : ℕ) (v : ℝ) => (X a v:ℝ) * (Y b v:ℝ) / v^2
  have hd := cov_average (M := M) (fun a => h a a) (fun a => physical X Y a a 1)
    (fun a ha => physical_one hx hy a a ha ha)
  have hp := cov_average (M := M) (fun a v => avg M (fun b => h a b v))
    (fun a => avg M (fun b => physical X Y a b 1))
    (fun a ha => cov_average (h a) (fun b => physical X Y a b 1)
      (fun b hb => physical_one hx hy a b ha hb))
  unfold covPart zeroCov
  rw [← hd.2,← hp.2,← integral_sub hd.1 hp.1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  exact cov_rearrange M (tableSample X v) (tableSample Y v) (v^2)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms zeroCov
#print axioms cov_average
#print axioms cov_rearrange
#print axioms physical_one
#print axioms cov_eq
