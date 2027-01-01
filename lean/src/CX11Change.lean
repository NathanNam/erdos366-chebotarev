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
    {G : ℕ} {β K X Y : Type} [Fintype β] {tag : β → Sector} {A : Env X}
    {B : Env Y} {j : Y → X} {c : β → ℝ} {ε : ℝ}
    {R : K → List (Entry β E)}

variable [Fintype K] {m : β → Multiplier E}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
  {ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m))}

/-- One finite relation before choosing any laboratory. Each letter
combines the same old vector and an independent residue vector. -/
def Change (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (m : β → Multiplier E)
    (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m))) : Prop :=
  (∀ a, (ns a).M = (ds a).M) ∧
  (∀ a l, (ns a).L l = Set.range (affineDigit (m l) ((ds a).L l))) ∧
  ∀ a w l i, ((ns a).f w l).val i =
    (m l).value * ((ds a).f w.1 l).val i + boundedDigit (m l) (w.2 a l i)

variable [Fintype X] [Nonempty X]

theorem change_at (h : Change ds m ns) {κ : ℝ} (L : ScaledModel v κ) (a : K) :
    Enlarged m a ((ds a).data L) (with_digits m (ns a) L) :=
  ⟨h.1 a,h.2.1 a,fun _ => h.2.2 a⟩

theorem change_of_one (L : ScaledModel v 0)
    (ex : ∀ a, Enlarged m a ((ds a).data L) (with_digits m (ns a) L)) :
    Change ds m ns := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _i in L.U.toFilter, True from .of_forall fun _ => trivial).exists
  exact ⟨fun a => (ex a).1, fun a => (ex a).2.1, fun a => (ex a).2.2 i⟩

theorem change_product (L : ScaledModel v 0) (h : Change ds m ns)
    (ind : Independent ds) : Independent ns :=
  preserve_product L (ds := ds) (ns := ns) (m := m) (change_at h L) ind

theorem make_change (L : ScaledModel v 0)
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (m : β → Multiplier E) :
    ∃ ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)),
      Change ds m ns := by
  choose ns h using fun a => Erdos366.DigitLifts.install m a (ds a)
  exact ⟨ns,change_of_one L (fun a => h a L)⟩

end
end Erdos366.SourceCost
