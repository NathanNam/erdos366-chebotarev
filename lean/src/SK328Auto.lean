import SK319End
import SK321End
import LevelStage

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Read366
set_option maxHeartbeats 7000000
variable {M : ℕ}

/-- A label-only scalar can be dropped from remaining312. -/
theorem automatic328 (T : Slots E M) (F : Family E) (hd : d.Regular) (i : S)
    (h : LabelProfile T (d.scalar i)) (σ : Gal(E/ℚ)) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ element249 d.mesh (port249 d d.mesh i σ) η (Real.exp δ) j) := by
  have hp := partition184 d hd
  obtain ⟨a,ha,H⟩ := labels321 d T d.mesh i F hp h hη
  refine ⟨a,ha,fun δ hδ => fromEventual276 ⟨0,?_⟩⟩
  filter_upwards [H δ hδ,eventually_gt_atTop 0] with j hj hp'
  exact ⟨j,⟨le_rfl,le_rfl⟩,hp',
    (direct249 d F d.mesh i σ hp (Real.one_lt_exp_iff.mpr hδ.1) j).mpr (hj σ)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.automatic328
