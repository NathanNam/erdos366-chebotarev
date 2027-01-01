import SK184PlainSplit
import OAI.NumberTheory.Beal.WindowPrice.Mix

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



open WindowPrice
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G)
    (l : ℕ) (sys : WindowPrice.System E)

/-- The background, outer taps and all signals stay fixed. The top of each
remaining tap varies affinely with the common perturbation. -/
theorem lowerContinuous202 :
    Continuous (fun η : ℝ => sys.C.cost (plain d b
      (fun h => t h - ShortRows.delta d h + 3*η) U a l)) := by
  apply sys.C_transfer.continuous_cost (t := fun η => plain d b
    (fun h => t h - ShortRows.delta d h + 3*η) U a l)
  intro u v s _
  simp only [splitPlain184]
  refine (Test.Mix.refl (plain184 d b U a l) s).add ?_
  unfold tapsY184
  refine Test.Mix.sum fun j _ => ?_
  simp only [topY184]
  exact Test.Mix.run (le_of_eq (by ring))

/-- The two-sided error controls every sufficiently small buffer, without
any gap or positivity assumptions on the input taps. -/
theorem lowerClose202 {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, |η| < δ →
      |sys.C.cost (plain d b (fun h => t h - ShortRows.delta d h + 3*η) U a l) -
        sys.C.cost (lower d b t U a l)| < ε := by
  have hc := (lowerContinuous202 d b t U a l sys).continuousAt (x := 0)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε he
  refine ⟨δ,hδ,fun η hη => ?_⟩
  have h' := @h η (by simpa only [Real.dist_eq,sub_zero] using hη)
  have hz : plain d b (fun h => t h - ShortRows.delta d h) U a l = lower d b t U a l := rfl
  simpa only [Real.dist_eq, mul_zero, add_zero, hz] using h'

theorem lower202 {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ sys.C.cost (plain d b
      (fun h => t h - ShortRows.delta d h + 3*η) U a l) ≤
        sys.C.cost (lower d b t U a l) + ε := by
  obtain ⟨δ,hδ,h⟩ := lowerClose202 d b t U a l sys he
  refine ⟨δ/2,half_pos hδ,?_⟩
  have h' := (abs_lt.mp (h (δ/2) (by
    rw [abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ))).2
  exact (sub_lt_iff_lt_add'.mp h').le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lowerContinuous202
#print axioms Erdos366.Skeleton.Neutral.lowerClose202
#print axioms Erdos366.Skeleton.Neutral.lower202
