import CV11Mean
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
  {Y Λ Z : Type} [Finite Y] [Nonempty Y] [AddCommGroup Z] {B : Env Y}
  {V : Λ → Type} [∀ w, AddCommGroup (V w)]

/-- Take a single joint price. Tap the actual functions with no recoding
and attach the whole marker test. Deduct the original background and
the seed of the representative of the joint marker reading. -/
def joint (L : ScaledModel v 0) (B : Env Y) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ) (q : List (Mark E B)) :=
  let Γ := Erdos366.TwoCuts.actual L B b
  let Δ := Γ.more (fun i =>
    (l.map fun w => Body.tap (L.series.lab i) (up (d w)) (g w ∘ y)).sum)
  let p := Internal.Read.rep ((tests q).read L)
  Asymptotic.st ((Δ.request p (fun _ => id)).price - Γ.price - p.P.seed.price)

def jointCost (L : ScaledModel v 0) (B : Env Y) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ) (q : List (Mark E B)) (c N : ℝ) :=
  ((dilation fun a => joint (L.scale a.val a.property) B b y g d l q) - c) / N

/-- Evaluate all literal taps in the same body, then the marker test.
The intermediate price cancels before taking the standard part. -/
theorem reading_joint (L : ScaledModel v 0) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ) (q : List (Mark E B))
    {I : Λ → Sector} (u : ∀ w, Table E B (I w) (g w ∘ y)) :
    reading L B b y g d l q = joint L B b y g d l q := by
  let Γ := Erdos366.TwoCuts.actual L B b
  have hx : Γ.Assigns (fun _ => B) (fun _ => id) :=
    (Ctx.assigns_base L.series (fun _ => B)).ext (Ctx.more_ext _ (fun i => b (L.series.lab i)))
  have e := body_realizes L u d l
  have k := e.eval_sup hx ((tests q).read L)
  rw [e hx] at k
  simp only [Body.comap_id] at k
  unfold reading
  rw [mixed_eval L Γ _ hx u g d l (fun _ => y) (fun _ _ _ _ _ => Iff.rfl) q,
      Test.read_add]
  unfold joint
  apply congrArg Asymptotic.st
  refine k.trans ?_
  let Δ := Γ.more (fun i => (l.map fun w => Body.tap (L.series.lab i) (up (d w)) (g w ∘ y)).sum)
  let p := Internal.Read.rep ((tests q).read L)
  let J := (Δ.request p (fun _ => id)).price
  change Δ.price - Γ.price + (J - Δ.price - p.P.seed.price) = J - Γ.price - p.P.seed.price
  abel

theorem mean_joint (L : ScaledModel v 0) (b : Family Y) (y : Y → Z)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ) (q : List (Mark E B))
    {I : Λ → Sector} (u : ∀ w, Table E B (I w) (g w ∘ y)) (c N : ℝ) :
    actualCost L B b y g d l q c N = jointCost L B b y g d l q c N := by
  have eq : (fun a : Factor => reading (L.scale a.val a.property) B b y g d l q) =
      (fun a : Factor => joint (L.scale a.val a.property) B b y g d l q) :=
    funext fun _ => reading_joint _ _ _ _ _ _ _ u
  unfold actualCost raw jointCost
  rw [eq]

end
end Erdos366.PacketCosts
