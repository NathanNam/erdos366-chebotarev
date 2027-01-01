import SK955End
import SK952End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open MeasureTheory Set Real Profile Sensor Asymptotic
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector) {N : ℕ}
set_option maxHeartbeats 4900000
set_option maxRecDepth 26000

theorem one956 {l : ℝ} (hl : 0 < l) (δ : ℝ) :
    Integrable (fun r => if l < r then δ/r else 0) logHaar ∧
      (∫ r, (if l < r then δ/r else 0) ∂logHaar) = δ/l := by
  have he : (fun r : ℝ => if l < r then δ/r else 0) =
      (Ioi l).indicator (fun r => δ * r⁻¹) := by
    funext r
    by_cases e : l < r
    · rw [ite_eq_left e,indicator_of_mem (show r ∈ Ioi l from e),div_eq_mul_inv]
    rw [ite_eq_right e,indicator_of_notMem (show r ∉ Ioi l from e)]
  rw [he]
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).mpr
      ((logHaar_integrableOn_Ioi_inv hl).const_mul δ)
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,logHaar_integral_Ioi_inv hl,
    div_eq_mul_inv]

theorem signed956 [Bose] (l δ : Fin (N+1) → ℝ) (hl : ∀ i, 0 < l i) :
    Integrable (correction952 l δ) logHaar ∧
    toll L I (correction952 l δ) = Asymptotic.const L.U (I.mass * ∑ i, δ i/l i) := by
  have h : Integrable (correction952 l δ) logHaar :=
    integrable_finsetSum _ (fun i _ => (one956 (hl i) (δ i)).1)
  refine ⟨h,?_⟩
  rw [integrated955 L I h]
  unfold correction952
  rw [integral_finsetSum _ (fun i _ => (one956 (hl i) (δ i)).1)]
  exact congrArg (fun x => Asymptotic.const L.U (I.mass*x))
    (Finset.sum_congr rfl fun i _ => (one956 (hl i) (δ i)).2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.one956
#print axioms Erdos366.Skeleton.Neutral.signed956
