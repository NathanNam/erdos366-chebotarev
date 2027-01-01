import SK1582Count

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


omit [IsGalois ℚ E]
open Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.SameGate

omit [Fintype L] in
theorem deepest1794 (shape : Tree L Unit) (sep : Separate shape) :
    ∃ l : L, occurs l shape ∧ level shape l = depth shape := by
  induction shape with
  | leaf _ l => exact ⟨l,rfl,rfl⟩
  | node _ _ a b ha hb =>
    obtain ⟨i,hi,ei⟩ := ha sep.1
    obtain ⟨j,hj,ej⟩ := hb sep.2.1
    rcases le_total (depth b) (depth a) with h|h
    · refine ⟨i,Or.inl hi,?_⟩
      rw [level,ite_eq_left hi,depth,max_eq_left h,ei]
    · have hn : ¬ occurs j a := fun h' => sep.2.2 j h' hj
      refine ⟨j,Or.inr hj,?_⟩
      rw [level,ite_eq_right hn,depth,max_eq_right h,ej]

theorem loss1794 (shape t : Tree L Unit) (sep : Separate shape)
    (lv : level shape = d.depth) (dep : depth t = depth shape) :
    jetLoss d = 3 ^ depth t := by
  obtain ⟨l,_,e⟩ := deepest1794 shape sep
  have eq : Finset.univ.sup d.depth = depth shape := by
    rw [← lv]
    exact le_antisymm (Finset.sup_le fun i _ => level_le shape i)
      (e.ge.trans (Finset.le_sup (f := level shape) (Finset.mem_univ l)))
  rw [jetLoss,eq,dep]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.deepest1794
#print axioms Erdos366.Skeleton.Neutral.loss1794
