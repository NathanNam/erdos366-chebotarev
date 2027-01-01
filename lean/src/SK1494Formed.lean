import SK1494Joined
import SK1494Independent
import CZ12Frame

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

variable {β K N X Y U V : Type} [Fintype β] [Fintype K] [Fintype N]
  [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]
  [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V]
  {tag : β → Sector} {A : Env X} {A' : Env U} {B : Env Y} {B' : Env V}
  {I : Sector} {t : Tree β Unit} {δ : 𝓞 E}
  {j : Y → X} {j' : V → U} {b : Family Y} {b' : Family V}
  {z : Y → K → Extension (batch G) δ} {z' : V → N → Extension (batch G) δ}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A} {ds' : N → Erdos366.TwoCuts.Leaves E G tag A'}

omit [IsGalois ℚ E] in
theorem formedProd1494 (u : Formed ds δ I t B j b z) (w : Formed ds' δ I t B' j' b' z') :
    Formed (dsum1494 ds ds') δ I t (B.prod B') (Prod.map j j') (jointBody1494 b b')
      (fun y => Sum.elim (z y.1) (z' y.2)) := by
  obtain ⟨a,g,hu,rfl⟩ := u
  obtain ⟨a',g',hw,rfl⟩ := w
  refine ⟨Sum.elim a a',blocks1494 g g',?_,?_⟩
  · have h : (fun i => leaf_map (dsum1494 ds ds' i)) =
        leaves1494 (fun i => leaf_map (ds i)) (fun i => leaf_map (ds' i)) := by
      funext i
      cases i <;> rfl
    rw [h]
    exact builtProd1494 hu hw
  · funext y i
    cases i <;> rfl

variable [Nonempty K] [Nonempty N]

def pairFrame1494 (a : Frame G δ K tag I t) (a' : Frame G δ N tag I t) :
    Frame G δ (K ⊕ N) tag I t := by
  cases a with
  | mk g0 _ _ _ _ f0 x0 =>
    cases a' with
    | mk g1 _ _ _ _ f1 x1 =>
      exact .mk _ _ _ _ _ (formedProd1494 f0 f1) (independent1494 g0 g1 x0 x1)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.formedProd1494
#print axioms Erdos366.Skeleton.Neutral.pairFrame1494
