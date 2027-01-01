import CX11Fixed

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
  {Y Z Λ : Type} [Finite Y] [Nonempty Y] [AddCommGroup Z]
  {V : Λ → Type} [∀ w, AddCommGroup (V w)]

/-- Total terminal price, less the pre-existing body and exactly one seed
per concrete marker coordinate. Every output tap is retained. -/
def receipt (L : ScaledModel v 0) (B : Env Y) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ)
    (r : List (Request L.series (fun _ => Y))) :=
  let Γ := (Ctx.base L.series (fun _ => B)).more (fun i => b (L.series.lab i))
  let full := terminal L.series (V := fun w _ => V w) (fun w _ => g w) d
    (l.map Sum.inr ++ r.map Sum.inl) Γ (fun _ => id) (fun _ => y)
  Asymptotic.st (full - Γ.price - (r.map fun a => a.probe.seed.price).sum)

omit [Finite Y] [Nonempty Y] in
theorem seed_sum (L : ScaledModel v 0) (l : List Λ)
    (r : List (Request L.series (fun _ => Y))) :
    ((l.map Sum.inr ++ r.map Sum.inl).map deduction).sum =
      (r.map fun a => a.probe.seed.price).sum := by
  rw [List.map_append,List.sum_append,List.map_map,List.map_map]
  have hz : (l.map (fun _ => (0 : Asymptotic L.U))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons w l ih => rw [List.map_cons,List.sum_cons,ih,zero_add]
  change (l.map (fun _ => (0 : Asymptotic L.U))).sum + _ = _
  rw [hz,zero_add]
  rfl

theorem receipt_eq (L : ScaledModel v 0) (B : Env Y) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ)
    (r : List (Request L.series (fun _ => Y))) :
    receipt L B b y g d l r =
      Asymptotic.st (mixed L (Erdos366.TwoCuts.actual L B b) g d l (fun _ => y) r) := by
  unfold mixed
  rw [bill_identity, seed_sum]
  rfl

/-- Empty output list and empty marker list deduct the entire background. -/
theorem empty_receipt (L : ScaledModel v 0) (B : Env Y) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) :
    receipt L B b y g d [] [] = 0 := by
  simp only [receipt,List.map_nil,List.append_nil,terminal,sub_self,List.sum_nil,map_zero]

end
end Erdos366.SourceCost
