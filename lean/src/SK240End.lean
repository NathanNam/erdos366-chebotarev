import SK240Half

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

/-- The light case now needs directional estimates only on the
conjugates fixed by the stabilizer of the marked point. -/
theorem fixed240 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T)
    (hD : partition d D) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      let ρ := Real.exp δ
      (∀ g : Gal(E/ℚ), (∀ r : Gal(E/ℚ), r (x/y) = x/y → r (g (x/y)) = g (x/y)) →
        ∃ L : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+L),
        matching223 x y (g x) (g y) D (ρ^t) ρ ≤ ρ^t*(2/3 + flagMass T/2 + ε/8)) →
      ∃ gap : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
        0 < t ∧ atBand d T D none σ η ρ t := by
  obtain ⟨a,ha,h⟩ := separate225 d T D σ hn he hx hT hst hD hη hε heps
  refine ⟨a,ha,?_⟩
  intro δ hδ ρ hm
  apply h δ hδ
  intro g
  by_cases hf : ∀ r : Gal(E/ℚ), r (x/y) = x/y → r (g (x/y)) = g (x/y)
  · exact hm g hf
  push Not at hf
  obtain ⟨r,hr,hmoved⟩ := hf
  have hρ : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  refine ⟨0,?_⟩
  filter_upwards [half240 D hx.1 hr hmoved hρ,
    upper223 d D hn he hD hρ (show 0 < ε/4 by positivity)] with j hj hu
  refine ⟨j,⟨le_rfl,le_rfl⟩,?_⟩
  have hw := mul_nonneg (pow_nonneg (zero_lt_one.trans hρ).le j) (flagMass_nonneg hT)
  linarith only [hj.trans hu, hw]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed240
