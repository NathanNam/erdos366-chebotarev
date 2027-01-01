import SK248Gap
import SK248Necessary
import SK248Surplus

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- Exact criterion including the order of all the original scalar
quantifiers. The widening in close248 is absorbed before δ is chosen. -/
theorem criterion248 :
    (∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
        atBand d T D (some i) σ η (Real.exp δ) t) ↔
    (∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
        (Real.exp δ)^t * (delta d (some i) - η) ≤
          poleSum183 d D i σ ((Real.exp δ)^t) (Real.exp δ)) := by
  constructor
  · intro H η hη
    obtain ⟨a,ha,h⟩ := H η hη
    refine ⟨a,ha,?_⟩
    intro δ hδ
    obtain ⟨g,hg⟩ := h δ hδ
    refine ⟨g,?_⟩
    filter_upwards [hg] with j hj
    obtain ⟨t,ht,hpos,hb⟩ := hj
    exact ⟨t,ht,hpos,necessary248 d T D i σ (Real.one_lt_exp_iff.mpr hδ.1) hb⟩
  · intro H η hη
    obtain ⟨a,ha,h⟩ := H (η/2) (half_pos hη)
    refine ⟨a,ha,?_⟩
    intro δ hδ
    obtain ⟨g,hg⟩ := h δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (close248 d T D i σ (Real.one_lt_exp_iff.mpr hδ.1) (half_lt_self hη))
    refine ⟨g,?_⟩
    filter_upwards [hg,eventually_ge_atTop N] with j hj hjN
    obtain ⟨t,ht,hpos,hb⟩ := hj
    exact ⟨t,ht,hpos,hN t (hjN.trans ht.1) hb⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.criterion248
