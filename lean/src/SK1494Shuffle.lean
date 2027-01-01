import SK1494Formed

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

abbrev cells1494 (J : Type) (G : ℕ) (m : β → Multiplier E) :=
  Erdos366.DigitPrice.Box J (batch G) (fun i => Residue (m i))

variable (m : β → Multiplier E)

def shuffle1494 (K N X U : Type) (G : ℕ) :
    (X × cells1494 K G m) × (U × cells1494 N G m) ≃ (X × U) × cells1494 (K ⊕ N) G m where
  toFun x := ((x.1.1,x.2.1),Sum.elim x.1.2 x.2.2)
  invFun y := ((y.1.1,fun i => y.2 (.inl i)),(y.1.2,fun i => y.2 (.inr i)))
  left_inv _ := rfl
  right_inv y := by
    refine Prod.ext rfl ?_
    funext i
    cases i <;> rfl

omit [IsGalois ℚ E] [Fintype X] [Nonempty X] [Fintype U] [Nonempty U] in
theorem shuffleIso1494 (A : Env X) (A' : Env U) (G : ℕ) (tag : β → Sector) :
    ((A.prod (Erdos366.PacketFamily.digits K G tag m)).prod
       (A'.prod (Erdos366.PacketFamily.digits N G tag m))).IsIso
      ((A.prod A').prod (Erdos366.PacketFamily.digits (K ⊕ N) G tag m))
      (shuffle1494 m K N X U G) := by
  intro I x y
  constructor
  · intro h
    refine ⟨⟨h.1.1,h.2.1⟩,?_⟩
    rintro (i|i)
    · exact h.1.2 i
    · exact h.2.2 i
  · exact fun h => ⟨⟨h.1.1,fun i => h.2 (.inl i)⟩,⟨h.1.2,fun i => h.2 (.inr i)⟩⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cells1494
#print axioms Erdos366.Skeleton.Neutral.shuffle1494
#print axioms Erdos366.Skeleton.Neutral.shuffleIso1494
