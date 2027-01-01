import SK1598End
import SK1595End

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
open scoped NumberField
set_option maxHeartbeats 1400000
set_option maxRecDepth 17000
variable (sys : System E) (pr : Finset Nat.Primes) (l : ℕ)
omit [IsGalois ℚ E]

theorem net1755 (p : Plan d G) (t : ℝ) (a : Fin p.A) (c : Alphabet d) :
    pieceNet228 d (separated1598 d p) sys pr l t a c = pieceNet228 d p sys pr l t a c := by
  have same (Z : ScaledModel sys.v₀ 0) :
      (tapped d (separated1598 d p) a c).read Z = (tapped d p a c).read Z := by
    rw [extraTap1598 d p a c]
    change (tapped d p a c + Test.tap (coding1598 (p.pkt a c)) 0).read Z = _
    rw [Test.read_add,Test.tap,Test.read_run,Cmd.read,Tap.read_zero,
      sup_bot_eq]
  have sub : sys.C.cost (tapped d (separated1598 d p) a c) = sys.C.cost (tapped d p a c) :=
    sys.C_transfer.cost_congr same
  have raw : sys.C.cost (piece228 d (separated1598 d p) pr l t a c) =
      sys.C.cost (piece228 d p pr l t a c) := by
    apply sys.C_transfer.cost_congr
    intro Z
    unfold piece228 piecePrior228
    erw [Test.read_add,Test.read_add,Test.read_add,same Z,Test.read_add Z (piecePrior228 d p pr l a c),
      Test.read_add Z (tapped d p a c + pieceMarkers228 d p a c),Test.read_add Z (tapped d p a c)]
    rfl
  unfold pieceNet228 bill228
  erw [raw,sub]
  rfl

theorem kept1755 (T : Type) [Fintype T] (p : Plan (blank1593 d T) G)
    (t : ℝ) (a : Fin p.A) (c : Alphabet d) :
    pieceNet228 d (separated1598 d (retain1595 d T p)) sys pr l t a c =
      pieceNet228 (blank1593 d T) p sys pr l t a (letters1595 d T c) := by
  refine (net1755 d sys pr l (retain1595 d T p) t a c).trans ?_
  unfold pieceNet228 bill228 localCap228 piece228 piecePrior228 pieceMarkers228
  erw [now1595 d T p c]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.net1755
#print axioms Erdos366.Skeleton.Neutral.kept1755
