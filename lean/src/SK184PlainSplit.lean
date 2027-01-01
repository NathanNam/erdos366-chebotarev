import SK184PlainData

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

variable [IsGalois ℚ E] (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)

/-- The unmodified taps, including every cap tap on the outer rows. -/
def outer184 : Test E (first d a).env :=
  ∑ i : Fin a.A, ∑ k : Fin (batch G), ∑ h : Padded d,
    Test.tap (literal (first d a) i k (pureBasis d b.rows (.inl h))) (a.floor i + U)

/-- The complete common part of the original and tiled tests. -/
def plain184 : Test E (first d a).env :=
  base (first d a) b.pr l + outer184 d b U a

theorem signalIdentity184 (j : tapIndex184 d a) :
    signal (first d a) j.1 j.2.1 (pureBasis d b.rows (.inr j.2.2)) = signalY184 d a j := by
  funext z
  unfold signal signalY184
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  simp [pureBasis]
  exact Or.inl rfl

theorem tapIdentity184 (j : tapIndex184 d a) :
    literal (first d a) j.1 j.2.1 (pureBasis d b.rows (.inr j.2.2)) =
      (⟨cut184 d a j,signalY184 d a j,typedY184 d a j,0⟩ : Tap E (first d a).env) := by
  exact Tap.ext rfl (signalIdentity184 d b a j) rfl

/-- This is equality of the actual multisets of instructions, before
taking prices or specializing the scale. Repetitions are preserved. -/
theorem splitPlain184 : plain d b t U a l = plain184 d b U a l + tapsY184 d t a := by
  unfold plain zeroTest plain184 outer184 extension
  have hs (f : Current d → Test E (first d a).env) :
      (∑ i, f i) = (∑ i, f (.inl i)) + ∑ j, f (.inr j) := Fintype.sum_sum_type _
  simp only [hs,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 1
  unfold tapsY184
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro h _
  exact congrArg (fun c => Test.tap c (a.floor i + t (SlotEnergy.block h)))
    (tapIdentity184 d b a (i,k,h))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.outer184
#print axioms Erdos366.Skeleton.Neutral.plain184
#print axioms Erdos366.Skeleton.Neutral.signalIdentity184
#print axioms Erdos366.Skeleton.Neutral.tapIdentity184
#print axioms Erdos366.Skeleton.Neutral.splitPlain184
