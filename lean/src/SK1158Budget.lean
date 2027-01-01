import SK1158Cut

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


open Erdos366.Noise Finset Real Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
set_option maxHeartbeats 4600000
set_option maxRecDepth 52000

def legCost1158 {S : Type} [Fintype S] (κ : ℝ) (m : S → ℝ) (b : ℕ) : ℝ :=
  κ * (∑ s, m s / 2 * (1+1/(b:ℝ)^2)) + κ * Fintype.card S * (log b / b)

theorem limit1158 {S : Type} [Fintype S] (κ : ℝ) (m : S → ℝ) :
    Tendsto (legCost1158 κ m) atTop (𝓝 (κ * ∑ s, m s / 2)) := by
  have h : Tendsto (fun b : ℕ => log b / b) atTop (𝓝 (0:ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  unfold legCost1158
  simpa only [mul_zero,add_zero] using
    (normalizedLimit1158 κ m).add (h.const_mul (κ * Fintype.card S))

variable {F X S : Type} [Field F] [NumberField F] {ι : S → Type}
    [Fintype S] [∀ s, Fintype (ι s)] [Fintype X] [Nonempty X]
    (R : Rig F X ι) (b : ℕ) (hb : 0 < b) (hsize : b^2 ≤ Nat.card X)

theorem actualCost1158 (κ : ℝ) (m : S → ℝ) :
    (∑ v : InfinitePlace F, (Place.inf v).weight *
      (κ/b * ((∑ s, b * (m s / 2 * (1+1/(b:ℝ)^2))) +
        log (Nat.card (cut1158 R b hb hsize).gears.idx)/2))) =
      legCost1158 κ m b := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [← sum_mul,Place.sum_weight_inf,one_mul,count1158,← mul_sum,mul_add,
    ← mul_assoc,div_mul_cancel₀ _ hp.ne',legCost1158]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.legCost1158
#print axioms Erdos366.Skeleton.Neutral.limit1158
#print axioms Erdos366.Skeleton.Neutral.actualCost1158
