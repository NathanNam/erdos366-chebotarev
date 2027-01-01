import SK184PlainCost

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

attribute [local instance] Erdos366.Columns.library_profiles
variable [IsGalois ℚ E] (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
    {m : ℕ} (D : tapIndex184 d a → Gal(E/ℚ) → Fin m → Band)

/-- Literal coordinate windows on the same alphabet as the stage.
The denominator is one and the marker has zero slope. -/
def coordWins184 : Test E (first d a).env :=
  ∑ j : tapIndex184 d a, ∑ σ : Gal(E/ℚ), ∑ i : Fin m,
    Test.win (Win.marker a.out (fun z => σ • signalY184 d a j z)
      (fun _ _ he => congrArg (σ • ·) (typedY184 d a j he)))
      (D j σ i) (topY184 d t a j)

theorem coordBase184 :
    plain184 d b U a l ≤ plain184 d b U a l + coordWins184 d t a D :=
  le_iff_exists_add.mpr ⟨_,rfl⟩

theorem coordHas184 (j : tapIndex184 d a)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    HasWindows184 (ι := fun _ => Fin m) (cut184 d a j) Z (D j)
      (topY184 d t a j) (signalY184 d a j)
      (plain184 d b U a l + coordWins184 d t a D) := by
  intro W z hz σ i
  rw [Test.read_add,World.sees_sup] at hz
  have h := hz.2
  simp only [coordWins184,Test.read_sum,World.sees_finset_sup,Finset.mem_univ,
    forall_true_left,Test.read_win,Win.sees_read] at h
  have hi := (((h.2 j).2 σ).2 i).2
  let w := Win.marker (A := (first d a).env) a.out (fun z => σ • signalY184 d a j z)
    (fun _ _ he => congrArg (σ • ·) (typedY184 d a j he))
  rw [Win.slope_one (w := w) rfl,Band.lid_zero] at hi
  exact hi

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coordWins184
#print axioms Erdos366.Skeleton.Neutral.coordBase184
#print axioms Erdos366.Skeleton.Neutral.coordHas184
