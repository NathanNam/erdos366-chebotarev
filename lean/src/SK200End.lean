import SK200Offset
import SK200Invariant
import SK199End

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


open Global366.SymStep Erdos366.Skeleton.ShortRows Global366.GainLink.Packet

/-- In the symmetric block the two short rows are now the only
existence input beyond the data of 8.6. No offset scalar is assumed. -/
theorem pairBand200 (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))
    (hn : 0 < n) (he : Even n) (hT : Wdata x y T) (hD : partition d D)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ gap : ℕ,
      (∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
        0 < t ∧ ∃ U, shortPair199 d T D σ ((Real.exp δ)^t) (Real.exp δ) ε U) →
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
        0 < t ∧ atBand d T D none σ η (Real.exp δ) t := by
  obtain ⟨a,ha,hh⟩ := offsets200 d D hn he hD hη
  exact ⟨a,ha,fun δ hδ =>
    syndeticLift199 d T D σ hn he hT (Real.one_lt_exp_iff.mpr hδ.1)
      hη hε heps (hh δ hδ)⟩

/-- The literal gap statement for the invariant scalar blocks,
with gap zero. -/
theorem invariantBand200 (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))
    (hD : partition d D) (hi : ∀ g u, d.scalar i g u = d.scalar i 1 u)
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
        atBand d T D (some i) σ η (Real.exp δ) t := by
  obtain ⟨a,ha,hh⟩ := invariantScalar200 d T D i σ hD hi hη
  refine ⟨a,ha,fun δ hδ => ⟨0,?_⟩⟩
  filter_upwards [hh δ hδ,eventually_gt_atTop 0] with j hj hp
  exact ⟨j,⟨le_rfl,le_rfl⟩,hp,hj⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairBand200
#print axioms Erdos366.Skeleton.Neutral.invariantBand200
