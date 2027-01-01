import SK277Tuple
import SK277Select
import SK277Nested
import SK277Rescale
import SK249Direct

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
variable (T : Family E) (D : Mesh)

/-- Select the tuple of labels *before* every accuracy and band-width
quantifier, for arbitrary scalar profiles. All blocks work together. -/
theorem fixedTuple277 (hD : partition d D) :
    ∃ τ : S → Gal(E/ℚ), ∀ η : ℝ, 0 < η →
      ∃ a : ℝ, 0 < a ∧ ∀ ε ∈ Set.Ioo 0 a,
        runs276 (fun k => 0 < k ∧ ∀ i, atBand d T D (some i) (τ i) η (Real.exp ε) k) := by
  let A := fun (τ : S → Gal(E/ℚ)) (θ δ : ℝ) =>
    runs276 (fun k => 0 < k ∧ ∀ i, atBand d T D (some i) (τ i) θ (Real.exp δ) k)
  have h : ∀ b : ℝ, 0 < b → ∃ τ θ δ, θ ∈ Set.Ioo 0 b ∧ δ ∈ Set.Ioo 0 b ∧ A τ θ δ := by
    intro b hb
    obtain ⟨θ,hθ,hθb⟩ := exists_between hb
    obtain ⟨a,ha,hf⟩ := tuple277 d T D hD hθ
    obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min ha hb)
    obtain ⟨τ,hτ⟩ := hf δ ⟨hδ,lt_of_lt_of_le hδ' (min_le_left _ _)⟩
    exact ⟨τ,θ,δ,⟨hθ,hθb⟩,⟨hδ,lt_of_lt_of_le hδ' (min_le_right _ _)⟩,hτ⟩
  obtain ⟨τ,hτ⟩ := freeze277 A h
  refine ⟨τ,fun η hη => ?_⟩
  obtain ⟨b,hb,hb'⟩ := margin277 (fun i => target249 D (port249 d D i (τ i))) hη
  obtain ⟨θ,δ,hθ,hδ,ha⟩ := hτ b hb
  refine ⟨δ/2,half_pos hδ.1,fun ε hε => ?_⟩
  refine rescale277 hε.1 (by linarith only [hε.2] : 2*ε ≤ δ) ha ?_
  rintro j k ⟨hj,hall⟩ hl hu
  have hk : 0 < k := by
    have hpos := (mul_pos hδ.1 (Nat.cast_pos.mpr hj)).trans_le hl
    exact Nat.cast_pos.mp (pos_of_mul_pos_right hpos hε.1.le)
  refine ⟨hk,fun i => ?_⟩
  have hr := direct249 d T D i (τ i)
  exact (hr hD (Real.one_lt_exp_iff.mpr hε.1) k).mp
    (nested277 D _ hδ.1 hε.1 (hb' θ δ hθ hδ i) hθ.1.le
      ((hr hD (Real.one_lt_exp_iff.mpr hδ.1) j).mpr (hall i)) hl hu)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixedTuple277
