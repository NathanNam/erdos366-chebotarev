import SK1494Lift
import SK1494Price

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

open Erdos366.UniformStep
open Erdos366.MarkerFee

variable [Nonempty K] [Nonempty N]

def changed1494 (a b : Frame G δ K tag I t) : Prop := Relation.ReflTransGen rewire1494 a b

omit [IsGalois ℚ E] in
theorem followed1494 {m : β → Multiplier E} {p p' q : Frame G δ K tag I t}
    (h : changed1494 p p') (a : Added m p q) :
    ∃ q', Added m p' q' ∧ changed1494 q q' := by
  unfold changed1494 at *
  induction h with
  | refl => exact ⟨q,a,.refl⟩
  | tail _ h ih =>
    obtain ⟨u,hu,hr⟩ := ih
    obtain ⟨v,hv,hv'⟩ := lift1494 m hu h
    exact ⟨v,hv,hr.tail hv'⟩

omit [IsGalois ℚ E] in
theorem samePrice1494 {p q : Frame G δ K tag I t} (h : changed1494 p q)
    {v : FinPlace E} (L₀ : ScaledModel v 0) (order : List K)
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (a : Λ → ℝ) (l : List Λ) (c : β → ℝ) (R : K → List (Entry β E)) :
    Erdos366.UniformStep.price L₀ (observe q order φ a l c R) =
    Erdos366.UniformStep.price L₀ (observe p order φ a l c R) := by
  unfold changed1494 at h
  induction h with
  | refl => rfl
  | tail _ h ih => exact (priceStable1494 h L₀ order φ a l c R).trans ih


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.changed1494
#print axioms Erdos366.Skeleton.Neutral.followed1494
#print axioms Erdos366.Skeleton.Neutral.samePrice1494
