import CY11Rates

namespace Erdos366.UniformStep
open Erdos366.DigitLifts Erdos366.SourceCost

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


/-- An endpoint retains the actual installation, order and linear test.
It carries no arbitrary price or estimate. -/
inductive Stage (E : Type) [Field E] [NumberField E] (G : ℕ) : Type 1 where
  | mk {β K X : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
      {tag : β → Sector} {A : Env X}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (δ : 𝓞 E) (t : Tree β Unit)
      {Y : Type} [Fintype Y] [Nonempty Y] (B : Env Y)
      (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ)
      (order : List K) {Λ : Type} {V : Λ → Type}
      [∀ i, AddCommGroup (V i)] [∀ i, Module (𝓞 E) (V i)]
      (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] V i)
      (d : Λ → ℝ) (l : List Λ) (c : β → ℝ) (R : K → List (Entry β E)) : Stage E G

variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {G : ℕ}

/-- The price is determined by the actual endpoint, with the prescribed
enlargement, in the same laboratory for every stage. -/
def price (L : ScaledModel v 0) (q : Stage E G) : ℝ := by
  cases q with
  | @mk β K X _ _ _ _ _ tag A ds δ t Y _ _ B j b y order Λ V _ _ φ d l c R =>
    exact sourceNet L ds t B j b y (fun w => (φ w).toAddMonoidHom) d l c (pad G) R order

def bounded (L : ScaledModel v 0) (q : Stage E G) : Prop := by
  cases q with
  | @mk β K X _ _ _ _ _ tag A ds δ t Y _ _ B j b y order Λ V _ _ φ d l c R =>
    exact Mean.Bdd (fun a : Factor => atZero (L.scale a.val a.property) ds B j b y
      (fun w => (φ w).toAddMonoidHom) d l c (pad G) R order)

end
end Erdos366.UniformStep
