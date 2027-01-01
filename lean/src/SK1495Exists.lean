import SK1495Code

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

open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open OAI.NumberTheory.Beal.Profile
open scoped NumberField


variable {v : FinPlace E} {sys : WindowPrice.System E} {Z : ScaledModel v 0}

omit [IsGalois ℚ E] in
theorem hasCode1495 (sys : WindowPrice.System E) {D : ℕ}
    (f : Frame G δ K tag I t)
    (order : List K) (all : ∀ i, i ∈ order)
    (size : order.length = Fintype.card K)
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (h : Λ → ℝ) (l : List Λ) (c : β → ℝ) (R : K → List (Entry β E))
    (hd : depth t ≤ D) (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (pos : ∀ i, 0 < c i) (w : Widths G R [] c (pad G))
    (ht : ∀ i, ∀ a ∈ R i, a.height = marker G) :
    ∃ z, coded1495 sys D (observe f order φ h l c R) z := by
  cases f with
  | mk ds B j b y u _ =>
    obtain ⟨T,off⟩ := (side_of_formed u).2.1
    exact ⟨_,hd,hj,all,size,ht,I,u,pos,w,T,off,
      (off.2 (fun i => (φ i).toAddMonoidHom) h l).choose,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hasCode1495
