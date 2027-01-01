import SK182Within
import SK182Level
import SK182ListHead
import SK182ListData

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


open Erdos366.Cells Erdos366.GraphLift Erdos366.SourceLists OAI.NumberTheory.Beal.Jets
open Erdos366.ManyBlocks
variable (b : Stage d) (v : FinPlace E) (e : E →+* ℂ_[v.resPrime])

/-- The step list on a present branch satisfies the recursive block priority rule. -/
theorem inside182 (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
    (ho : owner B = blockOrder182 d b)
    (g : Gal(E/ℚ)) (u : ℝ) (hu : 0 < u) :
    Within B (labels (batch182 d b g u)) (coeffs (batch182 d b g u)) := by
  apply within182
  · intro i
    rw [listLabel182]
    exact Fin.isLt _
  · rw [ho]
    exact listZero182 d b g u hu
  · rw [ho]
    exact listHead182 d b g u hu

/-- Ordered admissibility for the actual graph, before any choice of cutoffs. -/
theorem conditions182 (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
    (ho : owner B = blockOrder182 d b) (hb : padded d b) :
    Conditions B (tag (v := v) e (tileG182 d)) (tileQ182 d) (tilePos182 d b)
      (graphRows182 d b) (listData182 d b v e) (tileFamily178 d v.resPrime) := by
  intro z u hu
  by_cases h : ∃ g, branch182 v e g = z
  · obtain ⟨g,rfl⟩ := h
    rw [listAt182 d b v e g u hu]
    refine ⟨independentOld182 d b v e g hb hu, listLI182 d b g u hu,
      listPositive182 d b g u, ?_,inside182 d b B ho g u hu⟩
    intro k hk
    exact (levelOld182 d b v e g hu hk).trans (listLevel182 d b g u hb hu hk).symm
  · rw [listAbsent182 d b v e z h]
    let : IsEmpty (Original (tileFamily178 d v.resPrime)
        (tag (v := v) e (tileG182 d)) (tileQ182 d) u z) :=
      ⟨fun j => h ⟨tileG182 d j.val,j.property.2.1⟩⟩
    let : IsEmpty (Erdos366.SourceLists.Idx ([] : Batch E (Fintype.card (Coord n S)))) :=
      inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨linearIndependent_empty_type,linearIndependent_empty_type,
      fun i => isEmptyElim i, ?_,within182 B _ _ (fun i => isEmptyElim i)
        (fun i => isEmptyElim i) (fun _ => linearIndependent_empty_type)⟩
    intro l _
    simp only [Erdos366.Flag.level,Set.range_eq_empty,Submodule.span_empty]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inside182
#print axioms Erdos366.Skeleton.Neutral.conditions182
