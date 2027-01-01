import CX11Windows
import CX11Receipt
import CX11Capacity
import CX11Built

namespace Erdos366.SourceCost
open Erdos366.DigitLifts

noncomputable section
open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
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

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E}
    {G : ℕ} {β K X Y : Type} [Fintype β] {tag : β → Sector} {A : Env X}
    {B : Env Y} {j : Y → X} {c : β → ℝ} {ε : ℝ}
    {R : K → List (Entry β E)}
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype K]
    {I : Sector} {t : Tree β Unit} {δ : 𝓞 E} {b : Family Y}
    {y : Y → K → Extension (batch G) δ}
    {Λ : Type} {V : Λ → Type} [∀ w, AddCommGroup (V w)]

/-- Raw zero-scale cost at one laboratory. The observations act on
the actual output tuple. The requests act on the projected letters. -/
def atZero (L : ScaledModel v 0) (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (B : Env Y) (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ)
    (g : ∀ w, (K → Extension (batch G) δ) →+ V w) (d : Λ → ℝ) (l : List Λ)
    (c : β → ℝ) (ε : ℝ) (R : K → List (Entry β E)) (order : List K) :=
  receipt L B b y g d l (windows L ds j c ε R order)

/-- The source formula on a concrete family. Read every output tap and
all enlarged windows over the installed body. Deduct full capacities
after averaging and divide by the size of the packet list, batch and
root mass. There is no width proof, price system or bill code as input. -/
def sourceNet (L : ScaledModel v 0) (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (t : Tree β Unit) (B : Env Y) (j : Y → X) (b : Family Y)
    (y : Y → K → Extension (batch G) δ)
    (g : ∀ w, (K → Extension (batch G) δ) →+ V w) (d : Λ → ℝ) (l : List Λ)
    (c : β → ℝ) (ε : ℝ) (R : K → List (Entry β E)) (order : List K) :=
  ((Erdos366.PacketCosts.dilation fun a =>
    atZero (L.scale a.val a.property) ds B j b y g d l c ε R order) -
    totalCapacity (batch G) tag ε (marker G) R order) /
    ((order.length : ℝ) * batch G * (rootSector t).mass)

variable {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
    (L : ScaledModel v 0)
    (g : ∀ w, (K → Extension (batch G) δ) →+ V w) (d : Λ → ℝ) (l : List Λ)
    (order : List K)

omit [Fintype X] [Nonempty X] [Fintype K] in
theorem concrete_reading (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (hj : B.Local A j) (pos : ∀ a, 0 < c a) (width : Widths G R [] c ε) :
    atZero L ds B j b y g d l c ε R order =
      reading L B b y g d l ((Erdos366.TwoCuts.plan ds hj pos width).marks order) := by
  unfold atZero
  rw [windows_plan L ds hj pos width order,receipt_eq]
  rfl

theorem concrete_joint (side : Side ds (batch_positive G) δ I t B j b y)
    (pos : ∀ a, 0 < c a) (width : Widths G R [] c ε) :
    atZero L ds B j b y g d l c ε R order =
      Erdos366.PacketCosts.joint L B b y g d l ((Erdos366.TwoCuts.plan ds side.1 pos width).marks order) := by
  obtain ⟨T,offer⟩ := side.2.1
  rw [concrete_reading L g d l order ds side.1 pos width]
  exact reading_joint L b y g d l _ (offer.2 g d l).choose

theorem concrete_bdd (side : Side ds (batch_positive G) δ I t B j b y)
    (pos : ∀ a, 0 < c a) (width : Widths G R [] c ε) :
    Mean.Bdd (fun a : Factor =>
      atZero (L.scale a.val a.property) ds B j b y g d l c ε R order) := by
  obtain ⟨T,offer⟩ := side.2.1
  have same := funext fun a : Factor =>
    concrete_reading (L.scale a.val a.property) g d l order ds side.1 pos width (b := b) (y := y)
  rw [same]
  exact reading_bdd L offer g d l _

/-- Equality at the endpoints, with no accumulated error from either
deduction or from the change of lists. -/
theorem net_joint (side : Side ds (batch_positive G) δ I t B j b y)
    (pos : ∀ a, 0 < c a) (width : Widths G R [] c ε)
    (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K)
    (ht : ∀ a, ∀ r ∈ R a, r.height = marker G) :
    sourceNet L ds t B j b y g d l c ε R order =
    jointCost L B b y g d l ((Erdos366.TwoCuts.plan ds side.1 pos width).marks order)
      (∑ a, capacity (batch G) tag ε (R a))
      ((Fintype.card K:ℝ) * batch G * (rootSector t).mass) := by
  have same := funext fun a : Factor =>
    concrete_joint (L.scale a.val a.property) g d l order side pos width
  unfold sourceNet jointCost
  rw [same,total_eq _ _ _ _ _ _ all size ht,size]

end
end Erdos366.SourceCost
