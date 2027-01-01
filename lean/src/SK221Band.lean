import SK221End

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

/-- On every late failed symmetric band, the exceptional generator has
the full extra saving. The lift uses the original target atBand. -/
theorem failedBand221 (hn : 0 < n) (he : Even n) (hT : Wdata x y T)
    (hD : partition d D) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (heps : (n:ℝ) * ε < η/2) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      let ρ := Real.exp δ
      let s := ρ^j
      ¬ atBand d T D none σ η ρ j →
        bad183 (boxes221 d T D σ s ρ) (s * (-(2:ℝ)/3 + ε)) (s * (-(2:ℝ)/3 - ε/2)) := by
  obtain ⟨a,ha,hh⟩ := alternative221 d T D σ hn he hT hD hε
  obtain ⟨b,hb,hz⟩ := offsets200 d D hn he hD hη
  refine ⟨min a b,lt_min ha hb,fun δ hδ => ?_⟩
  have hρ := Real.one_lt_exp_iff.mpr hδ.1
  filter_upwards [hh δ ⟨hδ.1,lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩,
    hz δ ⟨hδ.1,lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩,
    liftBand199 d T D σ hn he hT hρ hη hε heps] with j hpair hz' hl
  intro ρ s hf
  obtain ⟨z,hz''⟩ := hz'
  exact hpair.resolve_left fun ⟨U,hU⟩ => hf (hl z U hz'' hU)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.failedBand221
