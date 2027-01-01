import SK184Rows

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Beal.NeutralSubstitution

/-- Existence of arbitrarily late, arbitrarily long runs with a fixed gap. -/
def runs276 (f : ℕ → Prop) : Prop :=
  ∃ gap : ℕ, ∀ B T : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+T), ∃ k ∈ Set.Icc j (j+gap), f k

theorem fromEventual276 {f : ℕ → Prop}
    (h : ∃ gap : ℕ, ∀ᶠ j : ℕ in atTop, ∃ k ∈ Set.Icc j (j+gap), f k) :
    runs276 f := by
  obtain ⟨gap,hg⟩ := h
  obtain ⟨t,ht⟩ := eventually_atTop.mp hg
  exact ⟨gap,fun B T => ⟨max B t,le_max_left ..,
    fun j hj => ht j ((le_max_right ..).trans hj.1)⟩⟩

/-- Only the mesh and family supplied to the actual application are used. -/
def separate276 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ (i : Option S) (σ : Gal(E/ℚ)) (η : ℝ), 0 < η →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀,
      runs276 (fun k => 0 < k ∧ atBand d b.family d.mesh i σ η (Real.exp δ) k)

theorem fromRows276 (hr : shortRows86) : separate276 := by
  intro K _ _ _ hi a b hab m hm he P S L _ _ _ D hD z hz i σ η hη
  obtain ⟨r,hp,hg⟩ := hr K hi a b hab z.family hz.1 hz.2.1 m hm he P S L D hD D.mesh
    (partition184 D hD) i σ η hη
  exact ⟨r,hp,fun δ hδ => fromEventual276 (hg δ hδ)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.runs276
#print axioms Erdos366.Skeleton.Neutral.fromEventual276
#print axioms Erdos366.Skeleton.Neutral.separate276
#print axioms Erdos366.Skeleton.Neutral.fromRows276
