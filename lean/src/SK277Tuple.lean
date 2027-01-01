import SK277Union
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
variable (T : Family E) (D : Mesh)

/-- One tuple works at once for every scalar block. Its entries are
allowed to differ but do not depend on the band index. -/
theorem tuple277 (hD : partition d D) {θ : ℝ} (hθ : 0 < θ) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ τ : S → Gal(E/ℚ),
      runs276 (fun k => 0 < k ∧ ∀ i, atBand d T D (some i) (τ i) θ (Real.exp δ) k) := by
  choose a ha h using fun i => someLabel248 d T D i hD hθ
  have he : ∀ᶠ u : ℝ in 𝓝 0, ∀ i, u < a i := eventually_all.mpr (fun i => gt_mem_nhds (ha i))
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨b,hb,fun δ hδ => ?_⟩
  have hlt : ∀ i, δ < a i := hb' (by simpa [Real.dist_eq, abs_of_pos hδ.1] using hδ.2)
  apply finiteUnion277 (fun (τ : S → Gal(E/ℚ)) (k : ℕ) =>
    0 < k ∧ ∀ i, atBand d T D (some i) (τ i) θ (Real.exp δ) k)
  apply fromEventual276
  refine ⟨0,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_all.mpr (fun i => h i δ ⟨hδ.1,hlt i⟩)] with j hj h₁
  choose τ hτ using h₁
  exact ⟨j,⟨le_rfl,le_rfl⟩,τ,hj,hτ⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tuple277
