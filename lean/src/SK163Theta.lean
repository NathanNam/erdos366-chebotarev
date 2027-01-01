import SK163Balance
import SK163Abel
import SK163Intervals
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200
open Erdos366.Skeleton.Prime (coefficient intervalSum)

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Weight log p on a rational prime, once per conjugacy class, not per place. -/
def oldClassLog (σ : Gal(E/ℚ)) (n : ℕ) : ℝ :=
  if oldClassPrime σ n then Real.log n else 0

/-- The fixed-field class Chebyshev estimate sufficient for Old.
Constants and thresholds may depend on the class. -/
def OldClassTheta : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ σ : Gal(K/ℚ), ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ range (⌊t⌋₊+1), oldClassLog σ n) -
        ((oldClass σ).card : ℝ) / (Module.finrank ℚ K : ℝ) * t| ≤ C*t / (Real.log t)^6

omit [IsGalois ℚ E] in
theorem old_class_nonneg (σ : Gal(E/ℚ)) (n : ℕ) :
    0 ≤ oldClassLog σ n / ((oldClass σ).card : ℝ) := by
  apply div_nonneg _ (oldClass_pos σ).le
  unfold oldClassLog
  split
  next h => exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  next => exact le_rfl

/-- Closed endpoints are retained in both sums. -/
theorem old_class_interval (σ : Gal(E/ℚ)) {x y : ℝ} (hxy : x ≤ y) :
    intervalSum {σ} (Set.Icc x y) =
      ∑ n ∈ range (⌊y⌋₊+1) with (Nat.cast n : ℝ) ∈ Set.Icc x y,
        (oldClassLog σ n / ((oldClass σ).card : ℝ)) / n := by
  rw [intervalSum,csSup_Icc hxy,sum_filter,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · have hw : coefficient {σ} n =
        if oldClassPrime σ n then 1 / ((oldClass σ).card : ℝ) else 0 :=
      old_coefficient_class σ ⟨n,hp⟩
    rw [hw]
    unfold oldClassLog
    simp only [hp,true_and]
    split
    · split <;> ring
    · rfl
  · have hn : ¬oldClassPrime σ n := fun h => hp h.1
    simp [hp,oldClassLog,hn]

omit [IsGalois ℚ E] in
/-- Divide the main term and the error by exactly the class size. -/
theorem old_class_normalize (σ : Gal(E/ℚ)) (C t : ℝ)
    (h : |(∑ n ∈ range (⌊t⌋₊+1), oldClassLog σ n) -
      ((oldClass σ).card : ℝ) / (Module.finrank ℚ E : ℝ) * t| ≤ C*t / (Real.log t)^6) :
    |(∑ n ∈ range (⌊t⌋₊+1), oldClassLog σ n / ((oldClass σ).card : ℝ)) -
      (1 / (Module.finrank ℚ E : ℝ)) * t| ≤
        (C / ((oldClass σ).card : ℝ))*t / (Real.log t)^6 := by
  have hc := oldClass_pos σ
  have he := div_le_div_of_nonneg_right h hc.le
  rw [← abs_of_pos hc] at he
  rw [← abs_div,sub_div,Finset.sum_div] at he
  have hmain : ((oldClass σ).card / (Module.finrank ℚ E : ℝ) * t) /
      ((oldClass σ).card : ℝ) = (1 / (Module.finrank ℚ E : ℝ)) * t := by
    rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ hc.ne']
    ring
  simp only [abs_of_pos hc,hmain] at he
  exact he.trans_eq (by ring)

theorem oldIntervals_of_theta (h : OldClassTheta) : OldIntervals := by
  intro K _ _ _ hi
  apply eventually_all.mpr
  intro σ
  obtain ⟨C,hC,hest⟩ := h K hi σ
  have hbound := old_abel _ (1 / (Module.finrank ℚ K : ℝ)) _
    (old_class_nonneg σ) (div_pos hC (oldClass_pos σ))
    (hest.mono fun t ht => old_class_normalize σ C t ht)
  filter_upwards [hbound] with G hG
  intro x y hx hxy
  rw [old_class_interval σ hxy,← one_div_mul_eq_div, tiny]
  exact hG x y hx hxy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldClassLog
#print axioms Erdos366.Skeleton.Neutral.OldClassTheta
#print axioms Erdos366.Skeleton.Neutral.old_class_nonneg
#print axioms Erdos366.Skeleton.Neutral.old_class_interval
#print axioms Erdos366.Skeleton.Neutral.old_class_normalize
#print axioms Erdos366.Skeleton.Neutral.oldIntervals_of_theta
