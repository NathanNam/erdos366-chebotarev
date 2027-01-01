import SK182Tiles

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


open Erdos366.Cells Erdos366.GraphLift OAI.NumberTheory.Beal.Jets
variable (v : FinPlace E) (e : E →+* ℂ_[v.resPrime]) (g : Gal(E/ℚ)) {u : ℝ}

omit [IsGalois ℚ E] in
theorem countAt182 (j : slot182 d v e g u) :
    counts d.marked j.val.1.val g u = tileQ182 d j.val := by
  have he : tileG182 d j.val = g := injectBranch182 v e j.property.2.1
  refine (congrArg (fun σ => counts d.marked j.val.1.val σ u) he.symm).trans ?_
  exact (d.step j.val.1.val).on_cell _ _ j.val.2.val.2.isLt u j.property.1

def oldMap182 (j : slot182 d v e g u) : {i : P // 1 ≤ counts d.marked i g u} :=
  ⟨j.val.1.val, by rw [countAt182 d v e g j]; exact j.property.2.2⟩

omit [IsGalois ℚ E] in
theorem oldInj182 : Function.Injective (oldMap182 d v e g (u := u)) := by
  rintro ⟨⟨i,a⟩,ha⟩ ⟨⟨j,b⟩,hb⟩ h
  have hv : i.val = j.val := congrArg (fun a : {x : P // 1 ≤ counts d.marked x g u} => a.val) h
  obtain rfl : i = j := Subtype.ext hv
  apply Subtype.ext
  apply congrArg (Sigma.mk i)
  exact tilePieces d i v a b (injectBranch182 v e (ha.2.1.trans hb.2.1.symm)) u ha.1 hb.1

omit [IsGalois ℚ E] in
theorem oldSurj182 (hu : 0 < u) : Function.Surjective (oldMap182 d v e g (u := u)) := by
  rintro ⟨i,hi⟩
  let r : ↥d.positiveMass := ⟨i,level_positive d g hu one_pos i hi⟩
  have h : u ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
    by_contra hout
    exact (Nat.ne_of_gt (show 0 < counts d.marked i g u from hi))
      ((d.step i).off_grid g u hu hout)
  obtain ⟨m,hm,hm'⟩ := Component.mesh_cell d.mesh h
  have ht := (d.step i).on_cell g m hm u hm'
  let j : PriorTile d r := ⟨(g,⟨m,hm⟩),ht ▸ (show 0 < counts d.marked i g u from hi)⟩
  exact ⟨⟨⟨r,j⟩,hm',rfl,j.property⟩,rfl⟩

def old182 (hu : 0 < u) :
    slot182 d v e g u ≃ {i : P // 1 ≤ counts d.marked i g u} :=
  Equiv.ofBijective _ ⟨oldInj182 d v e g,oldSurj182 d v e g hu⟩

omit [IsGalois ℚ E] in
theorem oldOrder182 (hu : 0 < u) (j : slot182 d v e g u) :
    counts d.marked (old182 d v e g hu j).val g u = tileQ182 d j.val :=
  countAt182 d v e g j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.countAt182
#print axioms Erdos366.Skeleton.Neutral.oldMap182
#print axioms Erdos366.Skeleton.Neutral.oldInj182
#print axioms Erdos366.Skeleton.Neutral.oldSurj182
#print axioms Erdos366.Skeleton.Neutral.old182
#print axioms Erdos366.Skeleton.Neutral.oldOrder182
