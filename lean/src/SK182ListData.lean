import SK182ListMask
import SK182Tiles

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
  (d : Presentation x y P S L n) (b : Stage d)

open OAI.NumberTheory.Beal.Jets
variable (v : FinPlace E) (e : E →+* ℂ_[v.resPrime])

/-- Absent branches and nonpositive inputs carry no rows. -/
def listData182 : SourceLists.Data v.resPrime E (Fintype.card (Coord n S)) :=
  fun z u => if h : ∃ g, branch182 v e g = z then
    if 0 < u then batch182 d b h.choose u else []
  else []

theorem listAbsent182 (z : Fontaine.Branch v.resPrime E)
    (hz : ¬∃ g, branch182 v e g = z) (u : ℝ) :
    listData182 d b v e z u = [] := by
  rw [listData182, dite_eq_right hz]

theorem listBranch182 (g : Gal(E/ℚ)) (u : ℝ) :
    listData182 d b v e (branch182 v e g) u =
      if 0 < u then batch182 d b g u else [] := by
  have h : ∃ r, branch182 v e r = branch182 v e g := ⟨g,rfl⟩
  rw [listData182,dite_eq_left h,injectBranch182 v e h.choose_spec]

theorem listAt182 (g : Gal(E/ℚ)) (u : ℝ) (hu : 0 < u) :
    listData182 d b v e (branch182 v e g) u = batch182 d b g u := by
  rw [listBranch182,ite_eq_left hu]

/-- All frequencies, including endpoints, factor through a finite mask
of half-open cell memberships. -/
theorem listStep182 (hd : d.Regular) :
    SourceLists.StepData (fun j => branch182 v e (tileG182 d j)) (listData182 d b v e) := by
  intro j
  have he : listData182 d b v e (branch182 v e (tileG182 d j)) =
      listMask182 d b (tileG182 d j) ∘ SlotEnergy.Window.locate d.mesh.N d.mesh.z :=
    funext fun u => (listBranch182 d b v e (tileG182 d j) u).trans
      (readMask182 d b (tileG182 d j) u hd).symm
  change (Set.range (listData182 d b v e (branch182 v e (tileG182 d j)))).Finite ∧ _
  rw [he]
  refine ⟨(Set.finite_range _).subset (Set.range_comp_subset_range _ _),fun y => ?_⟩
  exact (SlotEnergy.Window.measurable_locate _ _)
    (Set.toFinite {w | listMask182 d b (tileG182 d j) w = y}).measurableSet

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.listData182
#print axioms Erdos366.Skeleton.Neutral.listAbsent182
#print axioms Erdos366.Skeleton.Neutral.listBranch182
#print axioms Erdos366.Skeleton.Neutral.listAt182
#print axioms Erdos366.Skeleton.Neutral.listStep182
