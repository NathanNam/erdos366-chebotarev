import SK183Margin
import SK183BandSum
import SK183ScalarBand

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- Scalar case of 8.6. Only a one-sided estimate at this tolerance
is used. For this block the construction gives gap zero. -/
theorem scalarRun183 (hD : partition d D) {η : ℝ} (hη : 0 < η)
    (hpole : ∃ a > (0:ℝ), ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      main183 d D i (Real.exp δ) - η/3 ≤
        poleSum183 d D i σ ((Real.exp δ)^j) (Real.exp δ) / (Real.exp δ)^j) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀,
      ∀ᶠ j : ℕ in atTop, atBand d T D (some i) σ η (Real.exp δ) j := by
  obtain ⟨a,ha,hp⟩ := hpole
  obtain ⟨b,hb,hm⟩ := mainMargin183 d D i hD hη
  refine ⟨min a b,lt_min ha hb,fun δ hδ => ?_⟩
  have hr := Real.one_lt_exp_iff.mpr hδ.1
  have he := eventuallyMargin183 (C := |Real.log (discr E)| / Module.finrank ℚ E + 1)
    hr hη (hm δ ⟨hδ.1,(lt_min_iff.mp hδ.2).2⟩) (hp δ ⟨hδ.1,(lt_min_iff.mp hδ.2).1⟩)
  filter_upwards [he] with j hj
  exact scalarAt183 d T D i σ η (Real.exp δ) j hr (poleMean183 d D i σ _ _) hj

omit [IsGalois ℚ E] in
/-- Passage from the fixed-band main term to the literal quantifiers
of the scalar conclusion. No uniform convergence in δ is used. -/
theorem scalarLimit183 (hD : partition d D) {η : ℝ} (hη : 0 < η)
    (hpole : ∃ a > (0:ℝ), ∀ δ ∈ Set.Ioo 0 a,
      Tendsto (fun j : ℕ =>
        poleSum183 d D i σ ((Real.exp δ)^j) (Real.exp δ) / (Real.exp δ)^j)
        atTop (𝓝 (main183 d D i (Real.exp δ)))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
        atBand d T D (some i) σ η (Real.exp δ) t := by
  obtain ⟨a,ha,hh⟩ := hpole
  obtain ⟨b,hb,hs⟩ := scalarRun183 d T D i σ hD hη
    ⟨a,ha,fun δ hδ => ((hh δ hδ).eventually (lt_mem_nhds
      (sub_lt_self _ (show 0 < η/3 by linarith)))).mono (fun _ hx => hx.le)⟩
  refine ⟨b,hb,fun δ hδ => ⟨0,?_⟩⟩
  filter_upwards [hs δ hδ,eventually_gt_atTop 0] with j hj hpos
  exact ⟨j,⟨le_rfl,le_rfl⟩,hpos,hj⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalarRun183
#print axioms Erdos366.Skeleton.Neutral.scalarLimit183
