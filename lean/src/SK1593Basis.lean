import SK1593Map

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


open Global366.GainLink.Packet
open scoped BigOperators
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
omit [IsGalois ℚ E]
variable (T : Type) [Fintype T]

def signed1593 (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b) :
    {D : RowBasis E
      (fun j : {j // b ≤ counts d.marked j g u} => lift1593 T (d.rows.packetRows j.val))
      (fun i : {i // b ≤ finalOrders (scalar1593 d T) n g u i} =>
        final1593 T (d.rows.finalRows g u) i.val) //
        D.determinant = (d.rows.basis g u hu b hb).determinant} := by
  refine transport1593 (d.rows.basis g u hu b hb) (included1593 d T g u b hb).symm
    (lift1593 T) (liftInjective1593 T) _ ?_
  intro j
  exact (congrArg (final1593 T (d.rows.finalRows g u)) (same1593 d T g u b hb j)).symm.trans
    (finalOld1593 T _ _)

def basis1593 (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b) :
    RowBasis E
      (fun j : {j // b ≤ counts d.marked j g u} => lift1593 T (d.rows.packetRows j.val))
      (fun i : {i // b ≤ finalOrders (scalar1593 d T) n g u i} =>
        final1593 T (d.rows.finalRows g u) i.val) :=
  (signed1593 d T g u hu b hb).val

def system1593 :
    RowSystem E P (S ⊕ T) n (counts d.marked) (scalar1593 d T) where
  packetRows i := lift1593 T (d.rows.packetRows i)
  finalRows g u := final1593 T (d.rows.finalRows g u)
  basis := basis1593 d T

theorem levelDet1593 (g : Aut E) (u : ℝ) (b : ℕ) :
    (system1593 d T).levelDet g u b = d.rows.levelDet g u b := by
  by_cases hu : 0 < u
  · by_cases hb : 0 < b
    · simp only [RowSystem.levelDet,dite_eq_left hu,dite_eq_left hb]
      exact (signed1593 d T g u hu b hb).property
    · simp only [RowSystem.levelDet,dite_eq_left hu,dite_eq_right hb]
  · simp only [RowSystem.levelDet,dite_eq_right hu]

theorem log1593 : (system1593 d T).IntegrableLogdet := by
  intro g
  simp only [RowSystem.slotLog,levelDet1593]
  exact d.logInt g

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signed1593
#print axioms Erdos366.Skeleton.Neutral.basis1593
#print axioms Erdos366.Skeleton.Neutral.system1593
#print axioms Erdos366.Skeleton.Neutral.levelDet1593
#print axioms Erdos366.Skeleton.Neutral.log1593
