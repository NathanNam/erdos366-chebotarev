import SK199Band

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

/-- The passage to symmetric powers preserves the very same gap
allowed in the rank-two construction. -/
theorem syndeticLift199 (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))
    (hn : 0 < n) (he : Even n) (hT : Wdata x y T) {ρ η ε : ℝ}
    (hρ : 1 < ρ) (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2)
    (hscalar : ∀ᶠ j : ℕ in atTop, ∃ z : E, offsetScalar199 D n (ρ^j) ρ η z)
    (gap : ℕ)
    (hpairs : ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
      0 < t ∧ ∃ U, shortPair199 d T D σ (ρ^t) ρ ε U) :
    ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
      0 < t ∧ atBand d T D none σ η ρ t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hscalar.and (liftBand199 d T D σ hn he hT hρ hη hε heps))
  filter_upwards [hpairs,eventually_ge_atTop N] with j hj hjN
  obtain ⟨t,ht,hpos,U,hU⟩ := hj
  obtain ⟨⟨z,hz⟩,hband⟩ := hN t (hjN.trans ht.1)
  exact ⟨t,ht,hpos,hband z U hz hU⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.syndeticLift199
