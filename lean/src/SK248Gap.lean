import SK243End
import SK200Invariant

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
/-- On every sufficiently high band the two tests differ by an
arbitrarily small increase in the requested tolerance. -/
theorem close248 {ρ η η' : ℝ} (hr : 1 < ρ) (he : η < η') :
    ∀ᶠ j : ℕ in atTop,
      (ρ^j * (delta d (some i) - η) ≤ poleSum183 d D i σ (ρ^j) ρ) →
      atBand d T D (some i) σ η' ρ j := by
  let C := |Real.log (discr E)| / Module.finrank ℚ E + 1
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop (C / (η'-η)))] with j hj
  intro hp
  have hC := (div_lt_iff₀ (sub_pos.mpr he)).mp hj
  apply scalarAt183 d T D i σ η' ρ j hr (poleMean183 d D i σ _ _)
  change C < _
  linarith only [hC,hp]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.close248
