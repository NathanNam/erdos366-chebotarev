import SK198ContactGrid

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


open Erdos366.Fibres Erdos366.Cells
variable (b : Stage d) (a : Padded d) (w : FinPlace E)

/-- The unscaled count profile on one coordinate, including both groups
of dummy coordinates used by the graph. -/
def rowProfile198 : Gal(E/ℚ) → ℝ → ℕ :=
  Sum.elim (fun i : ↥d.positiveMass => counts d.marked i.val) (fun _ => 0) a

omit [IsGalois ℚ E] in
theorem rowStep198 : d.mesh.Step (rowProfile198 d a) := by
  cases a with
  | inl i => exact d.step i.val
  | inr _ => exact ⟨d.mesh.positive,d.mesh.increasing,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

abbrev rowTile198 := Fibre (tilePos182 d b) (b.xOrd a)
abbrev rowBands198 := subprofile (tileFamily178 d w.resPrime) (tilePos182 d b) (b.xOrd a)
abbrev rowG198 := part (tilePos182 d b) (tileG182 d) (b.xOrd a)
abbrev rowN198 := part (tilePos182 d b) (tileQ182 d) (b.xOrd a)

theorem rowPieces198 :
    Erdos366.Scalar.Pieces (v := w) (rowBands198 d b a w) (rowG198 d b a) :=
  subpieces _ _ _ (separate182 d b w) _

/-- Every tile occupies its own coordinate with exactly the full natural
multiplicity represented by the profile on its half-open cell. -/
theorem rowOrder198 (j : rowTile198 d b a) (t : ℝ)
    (ht : t ∈ (rowBands198 d b a w).active j) :
    rowProfile198 d a (rowG198 d b a j) t = rowN198 d b a j ∧ 0 < rowN198 d b a j := by
  have ha : Sum.inl j.val.1 = a := b.xOrd.injective j.property
  refine ⟨?_,j.val.2.property⟩
  refine (congrArg (fun c => rowProfile198 d c (rowG198 d b a j) t) ha.symm).trans ?_
  exact (d.step j.val.1.val).on_cell _ _ j.val.2.val.2.isLt t ht

/-- Conversely every positive entry yields a tile in this coordinate. -/
theorem rowTileExists198 (g : Gal(E/ℚ)) (t : ℝ) (ht : 0 < t)
    (ha : 0 < rowProfile198 d a g t) :
    ∃ j : rowTile198 d b a, rowG198 d b a j = g ∧ t ∈ (rowBands198 d b a w).active j := by
  have h : t ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
    by_contra hn
    exact ha.ne' ((rowStep198 d a).off_grid g t ht hn)
  obtain ⟨m,hm,hm'⟩ := Component.mesh_cell d.mesh h
  have he := (rowStep198 d a).on_cell g m hm t hm'
  have hp : 0 < rowProfile198 d a g (d.mesh.z m) := he ▸ ha
  cases a with
  | inl i =>
    let j : PriorTile d i := ⟨(g,⟨m,hm⟩),hp⟩
    exact ⟨⟨⟨i,j⟩,rfl⟩,rfl,hm'⟩
  | inr _ => exact (lt_irrefl (0:ℕ) ha).elim

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowProfile198
#print axioms Erdos366.Skeleton.Neutral.rowStep198
#print axioms Erdos366.Skeleton.Neutral.rowTile198
#print axioms Erdos366.Skeleton.Neutral.rowBands198
#print axioms Erdos366.Skeleton.Neutral.rowG198
#print axioms Erdos366.Skeleton.Neutral.rowN198
#print axioms Erdos366.Skeleton.Neutral.rowPieces198
#print axioms Erdos366.Skeleton.Neutral.rowOrder198
#print axioms Erdos366.Skeleton.Neutral.rowTileExists198
