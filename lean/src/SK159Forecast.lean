import SK159Block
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

variable (p : Nat.Primes) (v : PPlace E p.val)

/-- Subtract the two forecasts before taking the mean. At this point
the common width and every common depth have cancelled. -/
theorem coldForecast (ho : ordered d b) (W : ℝ) :
    testForecast d (localBasis d b p v) (· < ·) W (localDepth d b t U p v) =
      testForecast d (pureBasis d b.rows) (pureBefore d b.xOrd b.yOrd)
        W (Sum.elim (fun _ => U) (tCoord t)) + Module.finrank ℚ E * graphFlag d b p v := by
  unfold testForecast
  dsimp only
  rw [← Equiv.sum_comp b.readAt.symm]
  conv_lhs => rw [Fintype.sum_sum_type]
  conv_rhs => lhs; rw [Fintype.sum_sum_type]
  simp only [localDepth, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  change (∑ i : Padded d, U * (W + mixedLog d b p v (.inl i))) +
    (∑ j : Coord n S, (t (block j) + w d b p v j) * (W + mixedLog d b p v (.inr j))) =
    (∑ i : Padded d, U * (W + plainLog d b (.inl i))) +
    (∑ j : Coord n S, t (block j) * (W + plainLog d b (.inr j))) + _
  have hx (i : Padded d) : mixedLog d b p v (.inl i) = plainLog d b (.inl i) :=
    gammaFront d b p v ho i
  simp_rw [hx, add_mul, sum_add_distrib]
  rw [centeredCost,add_assoc]
  apply congrArg (_ + ·)
  apply congrArg (· + _)
  rw [sumByDepth,sumByDepth]
  simp_rw [blockGamma d b p v ho]

def mixedPrediction (a : Plan d G) (l : ℕ) : ℝ :=
  testForecast d (localBasis d b p v) (· < ·)
    (Calibration.fee (XZ d a) b.pr l) (localDepth d b t U p v)

/-- The pivot is deducted only on the pure side and hence contributes
with the positive sign when that side is subtracted. -/
theorem coldPrediction (hp : padded d b) (ho : ordered d b) (a : Plan d G) (l : ℕ) :
    mixedPrediction d b t U p v a l - purePrediction d b t U a l =
      coldCap d b t p v := by
  have hβ : (∑ j : Coord n S, tCoord t j * pureBeta d b.rows b.yOrd j) =
      pivotPart d t := by
    unfold tCoord pivotPart
    rw [sumByDepth]
    simp_rw [blockBeta d b hp ho]
  have hf : Calibration.fee (XZ d a) b.pr l = Calibration.fee (first d a) b.pr l := rfl
  rw [mixedPrediction, purePrediction, coldForecast d b t U p v ho, hf, hβ, coldCap]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coldForecast
#print axioms Erdos366.Skeleton.Neutral.mixedPrediction
#print axioms Erdos366.Skeleton.Neutral.coldPrediction
