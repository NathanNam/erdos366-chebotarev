import CT11Apply
import CV11Invariant
namespace Erdos366.PacketCosts
noncomputable section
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


variable {E : Type} [Field E] [NumberField E] {v : FinPlace E}

/-- One specified scale-zero lab and the invariant dilation mean, simultaneously
for every test, every assignment space and every packet count. -/
def Represents (S : WindowPrice.System E) (L : ScaledModel v 0) : Prop :=
  ∀ {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} (T : Test E B),
    S.C.cost T = dilation (fun g => (L.scale g.val g.property).testPrice.cost T)

variable {Y Λ Z : Type} [Finite Y] [Nonempty Y] [AddCommGroup Z] {B : Env Y}
    {V : Λ → Type} [∀ w, AddCommGroup (V w)]

/-- Actual list of inter-packet output observations and marker requests
over the entire installed body in a single laboratory. -/
def reading (L : ScaledModel v 0) (B : Env Y) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ) (q : List (Mark E B)) :=
  Asymptotic.st (mixed L (Erdos366.TwoCuts.actual L B b)
    g d l (fun _ => y) (askAt L q (fun _ => id)))

/-- Average the actual joint cost across dilations. Neither tables nor
a scalar background test appear in this definition. -/
def raw (L : ScaledModel v 0) (B : Env Y) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ) (q : List (Mark E B)) :=
  dilation fun a => reading (L.scale a.val a.property) B b y g d l q

/-- Capacity is subtracted once after taking the mean. -/
def actualCost (L : ScaledModel v 0) (B : Env Y) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ) (q : List (Mark E B)) (c N : ℝ) :=
  (raw L B b y g d l q - c) / N

theorem mean_error {S : WindowPrice.System E} {L : ScaledModel v 0}
    (repr : Represents S L) (T O : Test E B)
    (b : Family Y) (y : Y → Z) (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ)
    (q : List (Mark E B)) {e : ℝ}
    (h : ∀ Z : ScaledModel v 0, |reading Z B b y g d l q - labBill Z T O q| ≤ e) :
    |raw L B b y g d l q - (S.C.cost (T + (O + tests q)) - S.C.cost T)| ≤ e := by
  unfold raw
  rw [repr _, repr _, ← Mean.sub, ← Mean.sub]
  apply Mean.abs_le
  intro a
  have u := h (L.scale a.val a.property)
  rw [lab_identity] at u
  exact u

theorem after_capacity {x y e c N r : ℝ} (h : |x-y| ≤ e)
    (hN : 0 < N) (ce : e ≤ N*r) : |(x-c)/N - (y-c)/N| ≤ r := by
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hN,div_le_iff₀ hN,mul_comm r]
  exact h.trans ce

end
end Erdos366.PacketCosts
