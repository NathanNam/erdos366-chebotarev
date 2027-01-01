import SK1504Cell
import SK1503End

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


open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
  {J : Type} [Fintype J] [Nonempty J]

variable (a : Cell1504 G δ tag I t)

omit [IsGalois ℚ E] in
theorem oneCode1505 : ∃ T : Test E a.B, extends1503 T a.body (phase1503 E t G) := by
  have h := account_of_formed a.valid
  rw [overhead,Fintype.sum_unique] at h
  exact fixedCode1503 h

def code1505 : Test E a.B := (oneCode1505 a).choose

def piece1505 : Erdos366.Skeleton.Calibration.Piece E L G (rootSector t) tag where
  Ω := a.Y
  env := a.B
  leaf l k w := (a.leaf.f (a.back w) l).val k
  ht l k := (a.leaf.typed l k).comp (side_of_formed a.valid).1
  value k w := coeff1501 δ k (a.out w)
  typed k := (coeffFormed1501 a.valid).1 () k
  taps := code1505 a
  only := (oneCode1505 a).choose_spec.1

omit [IsGalois ℚ E] in
theorem pieceCode1505 : extends1503 (piece1505 a).taps a.body (phase1503 E t G) :=
  (oneCode1505 a).choose_spec

def toFrame1505 :
    Frame G δ Unit tag I t :=
  .mk _ _ _ _ _ a.valid a.free

omit [IsGalois ℚ E] in
theorem frameSource1505 (f : Frame G δ Unit tag I t) :
    ∃ a : Cell1504 G δ tag I t, toFrame1505 a = f := by
  cases f with
  | @mk X _ _ A ds Y _ _ B j b z build free =>
    exact ⟨{ X := X, A := A, leaf := ds (), Y := Y, B := B, back := j, body := b,
             out := fun w => z w (), valid := build, free := free },rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oneCode1505
#print axioms Erdos366.Skeleton.Neutral.code1505
#print axioms Erdos366.Skeleton.Neutral.piece1505
#print axioms Erdos366.Skeleton.Neutral.pieceCode1505
#print axioms Erdos366.Skeleton.Neutral.toFrame1505
#print axioms Erdos366.Skeleton.Neutral.frameSource1505
