import SK304End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal

/-- Only the scalar labels lacking the proved orbit-average transport.
There is no symmetric recurrence in this proposition. -/
def remaining312 (d : Presentation x y P S L n) (hd : d.Regular) (b : Stage d) : Prop :=
  ∀ i σ, ¬ matches304 d d.mesh i σ (chosen278 d b.family d.mesh (partition184 d hd) i) →
      ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
        runs276 (fun j => 0 < j ∧ element249 d.mesh (port249 d d.mesh i σ) η (Real.exp δ) j)

theorem fromElements312 (h : elements278) (hi : Imaginary E) (hx : Nonrational x y)
    (hn : 0 < n) (he : Even n) (hd : d.Regular) (b : Stage d) (hb : inputs d b) :
    remaining312 d hd b := by
  intro i σ hh
  apply (h E hi x y hx n hn he P S L d hd b hb).1 i σ
  intro e
  apply hh
  rw [e]
  exact fun _ _ _ => rfl

theorem scalar312 (hd : d.Regular) (b : Stage d) (hm : remaining312 d hd b)
    (i : S) (σ : Gal(E/ℚ)) (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ element249 d.mesh (port249 d d.mesh i σ) η (Real.exp δ) j) := by
  by_cases hh : matches304 d d.mesh i σ (chosen278 d b.family d.mesh (partition184 d hd) i)
  · obtain ⟨a,ha,h⟩ := common304 d b.family d.mesh (partition184 d hd) hη
    refine ⟨a,ha,fun δ hδ => ?_⟩
    obtain ⟨gap,hg⟩ := h δ hδ
    refine ⟨gap,fun B W => ?_⟩
    obtain ⟨t,ht,hw⟩ := hg B W
    refine ⟨t,ht,fun j hj => ?_⟩
    obtain ⟨k,hk,hk',hall⟩ := hw j hj
    exact ⟨k,hk,hk',hall i σ hh⟩
  exact hm i σ hh η hη

/-- No additional scalar task is needed when all orbit tables agree. -/
theorem constant312 (hd : d.Regular) (b : Stage d)
    (he : ∀ i σ τ, matches304 d d.mesh i σ τ) : remaining312 d hd b :=
  fun i σ h => (h (he i σ _)).elim


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.remaining312
#print axioms Erdos366.Skeleton.Neutral.fromElements312
#print axioms Erdos366.Skeleton.Neutral.scalar312
#print axioms Erdos366.Skeleton.Neutral.constant312
