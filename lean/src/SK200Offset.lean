import SK200Main
import SK200Mesh
import SK200Const
import SK199Boxes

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


open Global366.GainLink.Packet Erdos366.DMap Erdos366.Skeleton.ShortRows

/-- Supply the actual scalar in the symmetric lift with no
additional equidistribution or splitting hypothesis. -/
theorem offsets200 (D : Mesh) (hn : 0 < n) (he : Even n) (hD : partition d D)
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      ∃ z : E, offsetScalar199 D n ((Real.exp δ)^j) (Real.exp δ) η z := by
  let q := fun m => offsetOrder E n 1 ((D.z m + D.z (m+1))/2)
  have hm : main200 D q 1 = R (offsetOrder E n) / (Module.finrank ℚ E : ℝ) :=
    offsetMesh200 d D hn he hD
  obtain ⟨a,ha,hh⟩ := available200 D q (show 0 < η/4 by linarith)
    (|Real.log (discr E)| / Module.finrank ℚ E + 1)
  refine ⟨a,ha,fun δ hδ => ?_⟩
  filter_upwards [hh δ hδ] with j hj
  rw [hm] at hj
  exact constScalar200 E D q (pow_pos (Real.exp_pos δ) j)
    (Real.one_lt_exp_iff.mpr hδ.1) _ hj

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offsets200
