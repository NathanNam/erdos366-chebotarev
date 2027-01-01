import SK1500Normal
import SK1495Paired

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


open scoped BigOperators
open Global366.GainLink.Packet
open WindowPrice
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (i : Alphabet d)

omit [IsGalois ℚ E] in
theorem floorRead1503 {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    (bkg1500 d p e i).read Z =
      (∑ j, atomPull1499 d p e i j (atom1499 d p e i j).taps).read Z := by
  have zero (a : Fin p.A) (c : Alphabet d) :
      (tapped d p a c).read Z = (p.pkt a c).taps.read Z := by
    simp only [tapped, Test.read_add, Test.read_sum, Test.read_tap,
      Tap.read_zero, Finset.sup_bot, sup_bot_eq]
  simp only [bkg1500, Test.read_sum]
  refine Finset.sup_congr rfl fun j _ => ?_
  unfold atomPull1499 atom1499
  erw [Test.read_pull, Test.read_pull, zero]

omit [IsGalois ℚ E] in
theorem floorTaps1503 : (bkg1500 d p e i).Taps := by
  have keep {X Y : Type} {A : Env X} {B : Env Y}
      {f : Y → X} (hf : B.Local A f) (u : Test E A) (hu : u.Taps) :
      (u.pull hf).Taps := by
    induction u using Test.induct2 with
    | zero => rw [map_zero]; exact Test.all_zero _
    | tap t h =>
      rw [Test.tap, Test.pull_run, Cmd.pull]
      exact Test.all_tap _ _ _
    | win w D h => exact ((Test.all_win _ w D h).mp hu).elim
    | add x y hx hy =>
      rw [map_add]
      exact (Test.all_add _ _ _).mpr ⟨hx ((Test.all_add _ _ _).mp hu).1,
        hy ((Test.all_add _ _ _).mp hu).2⟩
  simp only [bkg1500, Test.Taps, Test.all_sum]
  intro j _
  unfold atomPull1499
  apply keep
  simp only [tapped, Test.Taps, Test.all_add, Test.all_sum, Test.all_tap,
    implies_true, and_true]
  exact (atom1499 d p e i j).only

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.floorRead1503
#print axioms Erdos366.Skeleton.Neutral.floorTaps1503
