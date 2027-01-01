import SK1504Index
import SK1504Split
import SK1504Cell
import SK1504Transport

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

variable (a : J → Cell1504 G δ tag I t)

def productForm1504 : Prop :=
  Formed (leaf1504 a) δ I t (Env.pi (fun j => (a j).B)) (back1504 a)
    (productBody1504 (fun j => (a j).body)) (values1504 a)

omit [Nonempty J] in
theorem uniqueMap1504 [Unique J] (X : J → Type) (A : ∀ j, Env (X j)) :
    (Env.pi A).IsIso (A default) (Equiv.piUnique X) := by
  intro D w w'
  refine ⟨fun h => h default,?_⟩
  intro h i
  obtain rfl : i = (default : J) := Subsingleton.elim _ _
  exact h

omit [IsGalois ℚ E] in
theorem oneForm1504 (hs : Subsingleton J) : productForm1504 a := by
  let : Unique J := ⟨⟨Classical.choice inferInstance⟩,fun _ => hs.elim _ _⟩
  let k : J := default
  let eq : J ≃ Unit := Equiv.ofUnique J Unit
  let x := fun i => (a i).X
  let y := fun i => (a i).Y
  have hx := uniqueMap1504 x (fun i => (a i).A)
  have hy := uniqueMap1504 y (fun i => (a i).B)
  have u := transportFormed1504 hx.symm hy.symm (formedIndex1504 eq (a k).valid)
  have hd : relabel1494 hx.symm ((fun _ : Unit => (a k).leaf) ∘ eq) = leaf1504 a := by
    funext i
    obtain rfl : i = (default : J) := hs.elim _ _
    rfl
  have hb : (fun P => ((a k).body P).comap (Equiv.piUnique y)) =
      productBody1504 (fun i => (a i).body) := by
    funext P
    rw [productBody1504,Fintype.sum_unique]
    rfl
  have hj : (Equiv.piUnique x).symm ∘ (a k).back ∘ (Equiv.piUnique y) = back1504 a := by
    funext w
    apply (Equiv.piUnique x).injective
    exact (Equiv.piUnique x).apply_symm_apply _
  have hv : (fun w (_ : J) => (a k).out w) ∘ (Equiv.piUnique y) = values1504 a := by
    funext w i
    obtain rfl : i = (default : J) := hs.elim _ _
    rfl
  change Formed (relabel1494 hx.symm ((fun _ : Unit => (a k).leaf) ∘ eq)) δ I t
    (Env.pi (fun i => (a i).B)) ((Equiv.piUnique x).symm ∘ (a k).back ∘ (Equiv.piUnique y))
    (fun P => ((a k).body P).comap (Equiv.piUnique y))
    ((fun w (_ : J) => (a k).out w) ∘ (Equiv.piUnique y)) at u
  rw [hd,hb,hj,hv] at u
  exact u

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.productForm1504
#print axioms Erdos366.Skeleton.Neutral.uniqueMap1504
#print axioms Erdos366.Skeleton.Neutral.oneForm1504
