import SK198Contact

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


open Erdos366.Layer Erdos366.Transport Erdos366.Cells
open OAI.NumberTheory.Beal.Jets Global366.RealLocal MeasureTheory
variable (s : S) (v₁ : FinPlace E)

/-- Active scalar cells in the final graph block. There is no packet
coordinate or multiplicity threshold in this indexing. -/
abbrev singleSlot198 := {z : Gal(E/ℚ) × Fin d.mesh.N //
  0 < d.scalar s z.1 (d.mesh.z z.2.val)}

def singleG198 (j : singleSlot198 d s) := j.val.1
def singleN198 (j : singleSlot198 d s) := d.scalar s j.val.1 (d.mesh.z j.val.2.val)

def singleBands198 : Erdos366.Cells.Family v₁.resPrime (singleSlot198 d s) where
  active j := Set.Ico (d.mesh.z j.val.2.val) (d.mesh.z (j.val.2.val+1))
  band j := OAI.NumberTheory.Beal.Profile.isBand_Ico
    (d.mesh.positive.trans_le (d.mesh.increasing.monotoneOn (Nat.zero_le _)
      j.val.2.isLt.le (Nat.zero_le _))) _

omit [IsGalois ℚ E] in
theorem singlePieces198 : Erdos366.Scalar.Pieces (v := v₁)
    (singleBands198 d s v₁) (singleG198 d s) := by
  intro j k hg t hj hk
  apply Subtype.ext
  refine Prod.ext hg (Fin.ext ?_)
  change d.mesh.z j.val.2.val ≤ t ∧ t < d.mesh.z (j.val.2.val+1) at hj
  change d.mesh.z k.val.2.val ≤ t ∧ t < d.mesh.z (k.val.2.val+1) at hk
  rcases lt_trichotomy j.val.2.val k.val.2.val with h | h | h
  · exact ((hj.2.trans_le (d.mesh.increasing.monotoneOn
      j.val.2.isLt k.val.2.isLt.le h)).not_ge hk.1).elim
  · exact h
  · exact ((hk.2.trans_le (d.mesh.increasing.monotoneOn
      k.val.2.isLt j.val.2.isLt.le h)).not_ge hj.1).elim

abbrev singleData198 := data (singleBands198 d s v₁)
  (tag (v := v₁) (Erdos366.SplitDigits.incl v₁) (singleG198 d s))
  (singleN198 d s) (Erdos366.Scalar.ones E (singleSlot198 d s))
  (Erdos366.Scalar.free_ones _ _ _ (singlePieces198 d s v₁))

omit [IsGalois ℚ E] in
theorem singleOrder198 (j : singleSlot198 d s) (t : ℝ)
    (ht : t ∈ (singleBands198 d s v₁).active j) :
    d.scalar s (singleG198 d s j) t = singleN198 d s j ∧ 0 < singleN198 d s j :=
  ⟨(d.scalarStep s).on_cell _ _ j.val.2.isLt t ht, j.property⟩

omit [IsGalois ℚ E] in
theorem singleExists198 (g : Gal(E/ℚ)) (t : ℝ) (ht : 0 < t)
    (ha : 0 < d.scalar s g t) :
    ∃ j : singleSlot198 d s, singleG198 d s j = g ∧ t ∈ (singleBands198 d s v₁).active j := by
  have h : t ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
    by_contra hn
    exact ha.ne' ((d.scalarStep s).off_grid g t ht hn)
  obtain ⟨m,hm,hm'⟩ := Component.mesh_cell d.mesh h
  have he := (d.scalarStep s).on_cell g m hm t hm'
  exact ⟨⟨(g,⟨m,hm⟩),he ▸ ha⟩,rfl,hm'⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.singleSlot198
#print axioms Erdos366.Skeleton.Neutral.singleG198
#print axioms Erdos366.Skeleton.Neutral.singleN198
#print axioms Erdos366.Skeleton.Neutral.singleBands198
#print axioms Erdos366.Skeleton.Neutral.singlePieces198
#print axioms Erdos366.Skeleton.Neutral.singleData198
#print axioms Erdos366.Skeleton.Neutral.singleOrder198
#print axioms Erdos366.Skeleton.Neutral.singleExists198
