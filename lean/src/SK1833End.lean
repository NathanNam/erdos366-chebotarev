import SK1832End
import CX11Change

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


omit [IsGalois ℚ E]
open Erdos366.SourceCost
open Erdos366.DigitLifts
open Erdos366.BatchGate (Split)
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

variable [Fintype K] {m : β → Section1817 E}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
  {ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m))}

/-- One finite relation before choosing any laboratory. Each letter
combines the same old vector and an independent residue vector. -/
def Change1833 (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (m : β → Section1817 E)
    (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m))) : Prop :=
  (∀ a, (ns a).M = (ds a).M) ∧
  (∀ a l, (ns a).L l = Set.range (combine1817 (m l) ((ds a).L l))) ∧
  ∀ a w l i, ((ns a).f w l).val i =
    (m l).value * ((ds a).f w.1 l).val i + (m l).lift (w.2 a l i)

variable [Fintype X] [Nonempty X]

theorem change_at1833 (h : Change1833 ds m ns) {κ : ℝ} (L : ScaledModel v κ) (a : K) :
    Enlarged1821 m a ((ds a).data L) (with_digits1830 m (ns a) L) := by
  exact ⟨h.1 a,h.2.1 a,fun _ => h.2.2 a⟩

theorem change_of_one1833 (L : ScaledModel v 0)
    (ex : ∀ a, Enlarged1821 m a ((ds a).data L) (with_digits1830 m (ns a) L)) :
    Change1833 ds m ns := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _i in L.U.toFilter, True from .of_forall fun _ => trivial).exists
  exact ⟨fun a => (ex a).1, fun a => (ex a).2.1, fun a => (ex a).2.2 i⟩

theorem change_product1833 (L : ScaledModel v 0) (h : Change1833 ds m ns)
    (inj : ∀ a l, Function.Injective (combine1817 (m l) ((ds a).L l)))
    (ind : Independent ds) : Independent ns := by
  exact   preserve_product1832 L (ds := ds) (ns := ns) (m := m) (change_at1833 h L) inj ind

theorem make_change1833 (L : ScaledModel v 0)
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (m : β → Section1817 E) :
    ∃ ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m)),
      Change1833 ds m ns := by
  choose ns h using fun a => install1832 m a (ds a)
  exact ⟨ns,change_of_one1833 L (fun a => h a L)⟩

omit [Fintype K] [Fintype X] [Nonempty X] in
theorem injective_change1833 {ξ M : ℝ} {Rnew : List (Entry β E)}
    (step : Step1821 v ξ G Rnew c ε M m)
    (clear : ∀ sp : Split E v.resPrime.val, ∀ a l,
      clear1817 sp (over v) (used Rnew l) (m l) ((ds a).L l)) :
    ∀ a l, Function.Injective (combine1817 (m l) ((ds a).L l)) := by
  obtain ⟨sp,_,_,_,_,hr,_⟩ := step
  exact fun a l => inject1817 sp (over v) _ _ (hr l) _ (clear sp a l)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Change1833
#print axioms Erdos366.Skeleton.Neutral.change_at1833
#print axioms Erdos366.Skeleton.Neutral.change_of_one1833
#print axioms Erdos366.Skeleton.Neutral.change_product1833
#print axioms Erdos366.Skeleton.Neutral.make_change1833
#print axioms Erdos366.Skeleton.Neutral.injective_change1833
