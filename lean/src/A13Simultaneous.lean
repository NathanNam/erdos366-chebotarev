import A13Family
import A13Mix
import A13Topology
import A13Probability

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}

open MeasureTheory

theorem continuous_part (T : Test K) (w : FinPlace K) :
    Continuous (fun P : Family H i t => part P T w) :=
  continuous_const.mul (continuous_const.sub
    ((continuous_sample_real (H := H) (i := i) (t := t) (v := w) T.sites
      (i ∘ T.entries)).comp (continuous_apply w)))

theorem continuous_bill (d : Demand K) :
    Continuous (fun P : Family H i t => bill P d) :=
  (continuous_finsetSum _ (fun w _ => continuous_part _ w)).sub continuous_const

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem simultaneous_finite [Fintype I] (hf : H.ProductFormulaAt i) (ht : 0 < t)
    (d : I → Demand K) :
    ∃ (s : Finset (Family H i t)) (w : Family H i t → ℝ), (∀ P ∈ s, 0 ≤ w P) ∧
      (∑ P ∈ s, w P) = 1 ∧ ∀ j, (∑ P ∈ s, w P * bill P (d j)) ≤ 0 := by
  let f (P : Family H i t) (j : I) := bill P (d j)
  have hc : Continuous f := continuous_pi fun j => continuous_bill (d j)
  exact exact_mix f (isCompact_range hc) (weighted_family hf ht d)

open scoped Classical in
theorem simultaneous_law (hf : H.ProductFormulaAt i) (ht : 0 < t)
    [MeasurableSpace (Family H i t)] [BorelSpace (Family H i t)] :
    ∃ μ : ProbabilityMeasure (Family H i t), ∀ d : Demand K,
      (∫ P, bill P d ∂(μ : Measure (Family H i t))) ≤ 0 := by
  apply probability_of_finite (fun d P => bill P d) continuous_bill
  intro r
  let e := Fintype.equivFin (↥r)
  obtain ⟨s,w,hw,hs,hd⟩ := simultaneous_finite hf ht (fun j => (e.symm j).val)
  refine ⟨s,w,hw,hs,fun d h => ?_⟩
  simpa only [Equiv.symm_apply_apply] using hd (e ⟨d,h⟩)

end
end Erdos366.Prices.Laws
