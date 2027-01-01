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

variable {J β : Type} [Fintype β] [Fintype J] {X U : J → Type}
  {A : ∀ j, Env (X j)} {B : ∀ j, Env (U j)} {tag : β → Sector}
  (m : β → Multiplier E) (e : ∀ j, U j ≃ X j × cells1494 Unit G m)

def gather1506 : (∀ j, U j) ≃ (∀ j, X j) × cells1494 J G m where
  toFun u := (fun j => (e j (u j)).1,fun j => (e j (u j)).2 ())
  invFun y := fun j => (e j).symm (y.1 j,fun _ => y.2 j)
  left_inv u := by
    funext j
    apply (e j).injective
    refine ((e j).apply_symm_apply _).trans ?_
    refine Prod.ext rfl ?_
    funext k
    cases k
    rfl
  right_inv y := by
    refine Prod.ext ?_ ?_
    · funext j
      exact congrArg Prod.fst ((e j).apply_symm_apply (y.1 j,fun _ => y.2 j))
    · funext j
      exact congrArg (fun q => q.2 ()) ((e j).apply_symm_apply (y.1 j,fun _ => y.2 j))

omit [IsGalois ℚ E] in
theorem gatherIso1506
    (he : ∀ j, (B j).IsIso ((A j).prod (Erdos366.PacketFamily.digits Unit G tag m)) (e j)) :
    (Env.pi B).IsIso ((Env.pi A).prod (Erdos366.PacketFamily.digits J G tag m)) (gather1506 m e) := by
  intro I x y
  constructor
  · intro h
    exact ⟨fun j => ((he j I (x j) (y j)).mp (h j)).1,
      fun j => ((he j I (x j) (y j)).mp (h j)).2 ()⟩
  · intro h j
    apply (he j I (x j) (y j)).mpr
    refine ⟨h.1 j,?_⟩
    rintro ⟨⟩
    exact h.2 j

def alongPi1506 (F : ∀ j, Env (X j))
    (ds : ∀ j, Erdos366.TwoCuts.Leaves E G tag (F j)) (j : J) :
    Erdos366.TwoCuts.Leaves E G tag (Env.pi F) :=
  alongLeaf1494 (ds j) (j:=fun x => x j) (fun _ _ _ h => h j)

omit [IsGalois ℚ E] in
theorem jointChange1506
    (he : ∀ j, (B j).IsIso ((A j).prod (Erdos366.PacketFamily.digits Unit G tag m)) (e j))
    (ds : ∀ j, Erdos366.TwoCuts.Leaves E G tag (A j))
    (ns : ∀ j, Erdos366.TwoCuts.Leaves E G tag (B j))
    (h : ∀ j, Change (fun _ : Unit => ds j) m
      (relabel1494 (he j) (fun _ : Unit => ns j))) :
    Change (alongPi1506 A ds) m
      (relabel1494 (gatherIso1506 m e he) (alongPi1506 B ns)) := by
  refine ⟨fun j => (h j).1 (),fun j => (h j).2.1 (),?_⟩
  intro j w l i
  exact (h j).2.2 () (w.1 j,fun _ => w.2 j) l i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gather1506
#print axioms Erdos366.Skeleton.Neutral.gatherIso1506
#print axioms Erdos366.Skeleton.Neutral.alongPi1506
#print axioms Erdos366.Skeleton.Neutral.jointChange1506
