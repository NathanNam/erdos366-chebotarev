import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import SK160Refine
import SK160Fast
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
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

private theorem contOne : Continuous rawOne := by
  unfold rawOne
  dsimp only
  fun_prop

private theorem contBetween :
    Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => rawBetween x.1 x.2) := by
  unfold rawBetween
  dsimp only
  fun_prop

variable (q : ∀ G : ℕ, Plan d G) (l : L) (V : Labels E L)

omit [IsGalois ℚ E] in
theorem feeEndpointLimit (z : FeeLabel E L) (hz : z.1 = l) :
    Tendsto (fun G => Calibration.reciprocal d (q G) z) atTop (𝓝 (plainCell (share d l)⁻¹ z)) := by
  simp_rw [reciprocal_eq,hz]
  have h := ((Real.continuous_exp.tendsto _).comp feeDelta.neg).const_mul ((share d l)⁻¹ * (1/z.2.2.hi))
  have h' := ((Real.continuous_exp.tendsto _).comp feeDelta).const_mul ((share d l)⁻¹ * (1/z.2.2.lo))
  simpa only [Function.comp_def,neg_zero,Real.exp_zero,mul_one,plainCell,recCell] using h.prodMk_nhds h'

/-- The static label set gives a finite sum of continuous functions.
Use continuity of x log x at zero, including coinciding endpoints. -/
theorem feeKernelLimit (hV : ∀ z ∈ V, z.1 = l) (φ : E →+* ℂ) :
    Tendsto (fun G => rawAt d (q G) V φ) atTop
      (𝓝 (directFee V (plainCell (share d l)⁻¹) φ)) := by
  have h (z) (hz : z ∈ V) := feeEndpointLimit d q l z (hV z hz)
  change Tendsto (fun G => directFee V (Calibration.reciprocal d (q G)) φ) atTop _
  unfold directFee
  refine Tendsto.div_const (Tendsto.sub (tendsto_finsetSum _ fun z hz =>
    (contOne.tendsto _).comp (h z hz)) (Tendsto.div_const
      (tendsto_finsetSum _ fun z hz => tendsto_finsetSum _ fun w hw => ?_) _)) _
  by_cases h₁ : z = w
  · simp only [ite_eq_left h₁]
    exact tendsto_const_nhds
  simp only [ite_eq_right h₁]
  by_cases h₂ : z.2.1 = w.2.1
  · simp only [ite_eq_left h₂]
    exact (contBetween.tendsto _).comp ((h z hz).prodMk_nhds (h w hw))
  simp only [ite_eq_right h₂]
  by_cases h₃ : z.2.1 = partner φ w.2.1
  · simp only [ite_eq_left h₃]
    have hh : Continuous mirror := by unfold mirror; fun_prop
    exact (contBetween.tendsto _).comp
      ((h z hz).prodMk_nhds ((hh.tendsto _).comp (h w hw)))
  simp only [ite_eq_right h₃]
  exact tendsto_const_nhds

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feeEndpointLimit
#print axioms Erdos366.Skeleton.Neutral.feeKernelLimit
