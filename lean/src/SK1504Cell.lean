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

structure Cell1504 (G : ℕ) (δ : 𝓞 E) (tag : L → Sector) (I : Sector) (t : Tree L Unit) where
  X : Type
  [fx : Fintype X]
  [nx : Nonempty X]
  A : Env X
  leaf : Erdos366.TwoCuts.Leaves E G tag A
  Y : Type
  [fy : Fintype Y]
  [ny : Nonempty Y]
  B : Env Y
  back : Y → X
  body : Family Y
  out : Y → Extension (batch G) δ
  valid : Formed (fun _ : Unit => leaf) δ I t B back body (fun w _ => out w)
  free : Independent (fun _ : Unit => leaf)

attribute [instance] Cell1504.fx Cell1504.nx Cell1504.fy Cell1504.ny

variable (a : J → Cell1504 G δ tag I t)

def leaf1504 (j : J) :
    Erdos366.TwoCuts.Leaves E G tag (Env.pi (fun j => (a j).A)) :=
  alongLeaf1494 (a j).leaf (j:=fun x => x j) (fun _ _ _ h => h j)

def back1504 (w : ∀ j, (a j).Y) : ∀ j, (a j).X := fun j => (a j).back (w j)

def values1504 (w : ∀ j, (a j).Y) (j : J) := (a j).out (w j)

omit [Nonempty J] [IsGalois ℚ E] in
theorem leafFree1504 : Independent (leaf1504 a) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro w w' h
    funext j
    apply (a j).free.1.1
    exact funext fun _ => congrFun h j
  · intro z
    have hz (j : J) := (a j).free.1.2 (fun _ => z j)
    exact ⟨fun j => (hz j).choose,funext fun j => congrFun (hz j).choose_spec ()⟩
  · intro U w w' h j
    exact (a j).free.2 U (w j) (w' j) (fun _ => h j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Cell1504
#print axioms Erdos366.Skeleton.Neutral.leaf1504
#print axioms Erdos366.Skeleton.Neutral.back1504
#print axioms Erdos366.Skeleton.Neutral.values1504
#print axioms Erdos366.Skeleton.Neutral.leafFree1504
