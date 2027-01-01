import SK142Tests

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
open WindowPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable (t : Option S → ℝ) (a : Plan d G)

/-- A batch slot and a coordinate, including the scalar blocks. -/
abbrev tapIndex184 := Fin a.A × Fin (batch G) × Coord n S

def cut184 (_j : tapIndex184 d a) : Cut := .full a.out

/-- The actual primed y-variable of this mixed slot. No copying of
the original packet alphabet or of the source variables is needed. -/
def signalY184 (j : tapIndex184 d a) (z : (first d a).Ω) : 𝓞 E :=
  ∑ i, a.mix j.1 i * (first d a).value i j.2.1 (.inr j.2.2) z

theorem typedY184 (j : tapIndex184 d a) :
    (first d a).env.Typed (cut184 d a j).I (signalY184 d a j) := by
  intro z z' he
  unfold signalY184
  exact Finset.sum_congr rfl fun i _ => congrArg (a.mix j.1 i * ·)
    ((first d a).typed i j.2.1 (.inr j.2.2) he)

def topY184 (j : tapIndex184 d a) : ℝ :=
  a.floor j.1 + t (SlotEnergy.block j.2.2)

def tapsY184 : Test E (first d a).env :=
  ∑ j : tapIndex184 d a, Test.tap
    ⟨cut184 d a j,signalY184 d a j,typedY184 d a j,0⟩ (topY184 d t a j)

variable [IsGalois ℚ E] (b : Stage d)

theorem positiveTop184 {M : ℝ} (hg : gaps d b M t) (hf : ∀ i, 0 ≤ a.floor i)
    (j : tapIndex184 d a) : 0 < topY184 d t a j := by
  exact add_pos_of_nonneg_of_pos (hf j.1) (by
    simpa only [sub_zero] using (hg (SlotEnergy.block j.2.2) 0 (Or.inl rfl)).2.1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tapIndex184
#print axioms Erdos366.Skeleton.Neutral.cut184
#print axioms Erdos366.Skeleton.Neutral.signalY184
#print axioms Erdos366.Skeleton.Neutral.typedY184
#print axioms Erdos366.Skeleton.Neutral.topY184
#print axioms Erdos366.Skeleton.Neutral.tapsY184
#print axioms Erdos366.Skeleton.Neutral.positiveTop184
