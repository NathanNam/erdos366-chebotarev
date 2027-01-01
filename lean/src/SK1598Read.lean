import SK1598Tap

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
variable (p : Plan d G)
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

omit [IsGalois ℚ E] in
theorem noSignal1598 {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Tap E A) (s : ℝ) :
    (Test.scale s (Test.tap t 0)).read Z = ⊥ := by
  rw [Test.tap,Test.scale_run,mul_zero,Test.read_run,Cmd.read,Tap.read_zero]

omit [IsGalois ℚ E] in
theorem tapRead1598 (a : Fin p.A) (c : Alphabet d) (s : ℝ) :
    (Test.scale s (tapped d (separated1598 d p) a c)).read Z =
    (Test.scale s (tapped d p a c)).read Z := by
  apply Eq.trans (congrArg (fun q : Test E (p.pkt a c).env => (Test.scale s q).read Z)
    (extraTap1598 d p a c))
  rw [map_add,Test.read_add,noSignal1598,sup_bot_eq]

variable {C : Type} [Fintype C] (j : C → Alphabet d)

omit [IsGalois ℚ E] in
theorem backgroundRead1598 (s : ℝ) :
    (Test.scale s (restrictTo d (separated1598 d p) j).background).read Z =
    (Test.scale s (restrictTo d p j).background).read Z := by
  change (Test.scale s (∑ a : Fin p.A, ∑ c, project d p j a c
    (tapped d (separated1598 d p) a (j c)))).read Z =
    (Test.scale s (∑ a : Fin p.A, ∑ c, project d p j a c (tapped d p a (j c)))).read Z
  simp only [map_sum,Test.read_sum]
  refine Finset.sup_congr rfl fun a _ => Finset.sup_congr rfl fun c _ => ?_
  apply Eq.trans (congrArg (fun q : Test E (p.pkt a (j c)).env =>
    (Test.scale s (project d p j a c q)).read Z) (extraTap1598 d p a (j c)))
  rw [map_add,map_add,Test.read_add]
  unfold project
  erw [Test.tap,Test.pull_run,Cmd.pull,Test.scale_run,mul_zero,Test.read_run,Cmd.read,Tap.read_zero,sup_bot_eq]

omit [IsGalois ℚ E] in
theorem unchanged1598 (s : ℝ) (T : Test E (restrictTo d p j).env) :
    ((show Test E (restrictTo d p j).env from Test.scale s (restrictTo d (separated1598 d p) j).background) + T).read Z =
    (Test.scale s (restrictTo d p j).background + T).read Z := by
  simp only [Test.read_add]
  exact congrArg (fun r => r ⊔ T.read Z) (backgroundRead1598 d p Z j s)

omit [IsGalois ℚ E] in
theorem sameCost1598 {Q : TestPrice E} (hq : Q.At v κ)
    (s : ℝ) (T : Test E (restrictTo d p j).env) :
    Q.cost ((show Test E (restrictTo d p j).env from Test.scale s (restrictTo d (separated1598 d p) j).background) + T) =
    Q.cost (Test.scale s (restrictTo d p j).background + T) := by
  exact hq.cost_congr fun Z₀ => unchanged1598 d p Z₀ j s T

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noSignal1598
#print axioms Erdos366.Skeleton.Neutral.tapRead1598
#print axioms Erdos366.Skeleton.Neutral.backgroundRead1598
#print axioms Erdos366.Skeleton.Neutral.unchanged1598
#print axioms Erdos366.Skeleton.Neutral.sameCost1598
