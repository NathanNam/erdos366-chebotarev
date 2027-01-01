import SK447End
import SK175Law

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


open WindowPrice
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (Y : Mux K A J (Fin 2) N)

theorem sectors457 :
    (∀ i, (Y.win (partner431 i)).cut.I ≤ (Y.win i).cut.J) ↔
    (∀ i, (Y.win i).cut.J = (Y.win i).cut.I) ∧ (Y.win 0).cut.I = (Y.win 1).cut.I := by
  constructor
  · intro h
    constructor
    · intro i
      have hx := h (partner431 i)
      rw [show partner431 (partner431 i) = i by fin_cases i <;> rfl] at hx
      exact le_antisymm (Y.win i).cut.le (hx.trans ((Y.win (partner431 i)).cut.le.trans (h i)))
    · exact le_antisymm ((h 1).trans (Y.win 1).cut.le) ((h 0).trans (Y.win 0).cut.le)
  · rintro ⟨hf,he⟩ i
    rw [hf]
    fin_cases i
    · exact he.ge
    · exact he.le

theorem single457 (h : ∀ i, (Y.win i).cut.J = (Y.win i).cut.I)
    (i : Fin 2) (c : Y.Piece i) : c = Y.core i := by
  obtain ⟨y,hh⟩ := c
  apply Subtype.ext
  change y = (Y.win i).cut.J
  rw [Cut.parts_self _ (h i), Finset.mem_singleton] at hh
  exact hh.trans (h i).symm

theorem paired457 (h : ∀ i, (Y.win (partner431 i)).cut.I ≤ (Y.win i).cut.J) :
    ∀ i, ∀ c : Y.Piece i, c = Y.core i :=
  single457 Y ((sectors457 Y).mp h).1

omit [IsGalois ℚ E] in
theorem markers457 (a : Plan d G) :
    Test.All (fun w => w.cut.J = w.cut.I ∧ w.d = 1 ∧ w.tau = 0) (first d a).markers := by
  simp only [Calibration.first, restrictTo, project, windows, map_add, map_sum,
    Test.all_sum, Test.all_add]
  intro i _ c _
  constructor <;> intro z _ k _ <;>
    erw [Test.win, Test.pull_run, Cmd.pull] <;>
    exact (Test.all_win _ _ _ _).mpr ⟨rfl,rfl,rfl⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sectors457
#print axioms Erdos366.Skeleton.Neutral.single457
#print axioms Erdos366.Skeleton.Neutral.paired457
#print axioms Erdos366.Skeleton.Neutral.markers457
