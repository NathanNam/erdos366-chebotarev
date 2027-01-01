import SK182ListBatch
import FlagIntegral

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Erdos366 Erdos366.SourceLists
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d) (g : Gal(E/ℚ)) (u : ℝ)

/-- The whole list, including the symmetric orders, uses the left
endpoint of the half-open cell. No endpoint exception is needed. -/
theorem listCell182 (hd : d.Regular) (m : ℕ) (hm : m < d.mesh.N)
    (hu : u ∈ Set.Ico (d.mesh.z m) (d.mesh.z (m+1))) :
    batch182 d b g u = batch182 d b g (d.mesh.z m) := by
  unfold batch182
  rw [Component.orders_steps d.mesh d.rows d.step d.scalarStep g m hm u hu,
    hd g m hm u hu]

/-- Off the mesh the packet counts vanish. The level-one basis
bijection rules out *all* active final rows even though their
coefficient function need not be regular there. -/
theorem listOff182 (hu : 0 < u) (h : u ∉ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N)) :
    batch182 d b g u = [] := by
  have hem : IsEmpty (Live d g u 1) := by
    refine ⟨fun j => ?_⟩
    let i := (d.rows.basis g u hu 1 one_pos).reindex j
    have hp : 0 < counts d.marked i.val g u := i.property
    exact hp.ne' ((d.step i.val).off_grid g u hu h)
  rw [← List.length_eq_zero_iff, listLength182, Fintype.card_eq_zero_iff.mpr hem]

def listMask182 (w : SlotEnergy.Window.Mask d.mesh.N) :
    Batch E (Fintype.card (Coord n S)) :=
  if h : ∃ j, w j = true then batch182 d b g (d.mesh.z h.choose.val) else []

theorem readMask182 (hd : d.Regular) :
    listMask182 d b g (SlotEnergy.Window.locate d.mesh.N d.mesh.z u) =
      if 0 < u then batch182 d b g u else [] := by
  unfold listMask182
  split
  · next h =>
    have hm : u ∈ Set.Ico (d.mesh.z h.choose.val) (d.mesh.z (h.choose.val+1)) := by
      simpa [SlotEnergy.Window.locate] using h.choose_spec
    have hz : 0 < d.mesh.z h.choose.val := d.mesh.positive.trans_le
      (d.mesh.increasing.monotoneOn (Nat.zero_le _) h.choose.isLt.le (Nat.zero_le _))
    rw [ite_eq_left (hz.trans_le hm.1),listCell182 d b g u hd _ h.choose.isLt hm]
  · next h =>
    split
    · next hu => exact (listOff182 d b g u hu (fun hm => h (SlotEnergy.Window.located hm))).symm
    · rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.listCell182
#print axioms Erdos366.Skeleton.Neutral.listOff182
#print axioms Erdos366.Skeleton.Neutral.listMask182
#print axioms Erdos366.Skeleton.Neutral.readMask182
