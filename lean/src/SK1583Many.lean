import SK1503End
import SK1537Tap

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


open WindowPrice Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 740000
set_option maxRecDepth 9800
omit [IsGalois ℚ E]
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

theorem families1583 {J X : Type} [Finite X] [Nonempty X] {A : Env X}
    (P : J → Read Z.series (fun _ => A)) (b : J → Family X)
    (hp : ∀ j, (P j).Realizes (fun i => b j (Z.series.lab i))) (s : Finset J) :
    (s.sup P).Realizes (fun i => ∑ j ∈ s, b j (Z.series.lab i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty,Finset.sum_empty]
    exact Internal.Read.realizes_bot
  | @insert j s hj ih =>
    simp only [Finset.sup_insert,Finset.sum_insert hj]
    exact (hp j).sup ih

theorem prior1583 (p : Plan d G) :
    (XZ d p).background.read Z =
      (∑ x : Fin p.A × Alphabet d,
        project d p id x.1 x.2 (p.pkt x.1 x.2).taps).read Z := by
  have zero (a : Fin p.A) (c : Alphabet d) :
      (tapped d p a c).read Z = (p.pkt a c).taps.read Z := by
    simp only [tapped, Test.read_add, Test.read_sum, Test.read_tap,
      Tap.read_zero, Finset.sup_bot, sup_bot_eq]
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ c, project d p id a c (tapped d p a c)).read Z = _
  simp only [Test.read_sum]
  refine Finset.sup_congr rfl fun a _ => Finset.sup_congr rfl fun c _ => ?_
  unfold project
  erw [Test.read_pull,Test.read_pull,zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.families1583
#print axioms Erdos366.Skeleton.Neutral.prior1583
