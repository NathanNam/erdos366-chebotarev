import CY11Apply
import CW11Choose

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.SourceCost Erdos366.UniformStep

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

variable {β K : Type} [Fintype β] [Fintype K] [Nonempty K]
  {G : ℕ} {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {t : Tree β Unit}

/-- A packet family before the lists and output test are chosen. -/
inductive Frame (G : ℕ) (δ : 𝓞 E) (K : Type) [Fintype K] [Nonempty K]
    (tag : β → Sector) (I : Sector) (t : Tree β Unit) : Type 1 where
  | mk {X : Type} [Fintype X] [Nonempty X] {A : Env X}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
      {Y : Type} [Fintype Y] [Nonempty Y] (B : Env Y)
      (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ)
      (_built : Formed ds δ I t B j b y) (_free : Independent ds)

def Sized (H : ℝ) (q : Frame G δ K tag I t) : Prop := by
  cases q with
  | mk ds _ _ _ _ _ _ => exact Envelope ds H

def observe (q : Frame G δ K tag I t) (order : List K)
    {Λ : Type} {V : Λ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (𝓞 E) (V i)]
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] V i)
    (d : Λ → ℝ) (l : List Λ) (c : β → ℝ) (R : K → List (Entry β E)) : UniformStep.Stage E G := by
  cases q with
  | mk ds B j b y _ _ => exact UniformStep.Stage.mk (Λ := Λ) (V := V) ds δ t B j b y order φ d l c R

/-- Retain the actual multiplier in the affine change, including the
assignment map. This relation has no test, marker, price or error term. -/
inductive Added (m : β → Multiplier E) :
    Frame G δ K tag I t → Frame G δ K tag I t → Prop where
  | mk {X : Type} [Fintype X] [Nonempty X] {A : Env X}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
      {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
      {j : Y → X} {b : Family Y} {y : Y → K → Extension (batch G) δ}
      (left : Formed ds δ I t B j b y) (old : Independent ds)
      (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)))
      {Z : Type} [Fintype Z] [Nonempty Z] {B' : Env Z}
      {k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun i => Residue (m i))}
      {b' : Family Z} {z : Z → K → Extension (batch G) δ}
      (right : Formed ns δ I t B' k b' z) (new : Independent ns)
      (_chg : Change ds m ns) :
      Added m (.mk ds B j b y left old) (.mk ns B' k b' z right new)

end
end Erdos366.RunFactors
