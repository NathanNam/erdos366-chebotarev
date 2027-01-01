import CV11Indep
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


variable {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β K X : Type} [Fintype β] [Fintype K] {tag : β → Sector} {A : Env X}

variable [Fintype X] [Nonempty X] {v : FinPlace E}
    {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
    {m : β → Multiplier E}
    {ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m))}

/-- A single equality of enlarged letters forces equality of both factors
at this packet and leaf. No coprimality or cardinality assumption is used. -/
theorem unpair (L : ScaledModel v 0)
    (ex : ∀ a, Expanded m a ((ds a).data L) (with_digits m (ns a) L))
    (a : K) (l : β)
    (x z : X × Erdos366.DigitPrice.Box K (batch G) (fun k => Residue (m k)))
    (eq : (ns a).f x l = (ns a).f z l) :
    (ds a).f x.1 l = (ds a).f z.1 l ∧ x.2 a l = z.2 a l := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _i in L.U.toFilter, True from .of_forall fun _ => trivial).exists
  have val : ∀ w, ((ns a).f w l).val =
      affine (m l) ((ds a).L l) ((ds a).f w.1 l, w.2 a l) :=
    fun w => funext fun j => (ex a).2.2 i w l j
  have h := affine_injective (m l) ((ds a).L l)
    ((val x).symm.trans ((congrArg Subtype.val eq).trans (val z)))
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

/-- All enlarged tuples actually occur. Use the whole image alphabet, not
just the coordinate equation. -/
theorem onto (L : ScaledModel v 0)
    (ex : ∀ a, Expanded m a ((ds a).data L) (with_digits m (ns a) L))
    (h : Independent ds) : Function.Surjective (assignment ns) := by
  intro w
  have hit : ∀ a l, ∃ v : ↥((ds a).L l) × (Fin (batch G) → Residue (m l)),
      affine (m l) ((ds a).L l) v = (w a l).val := by
    intro a l
    have e : (ns a).L l = Set.range (affine (m l) ((ds a).L l)) := (ex a).2.1 l
    have u := (w a l).property
    exact (Set.ext_iff.mp e (w a l).val).mp u
  choose v' hv using hit
  obtain ⟨x,hx⟩ := h.1.2 (fun a l => (v' a l).1)
  let z := (x, fun a l => (v' a l).2)
  refine ⟨z,?_⟩
  funext a l
  apply Subtype.ext
  obtain ⟨i,_⟩ := (show ∀ᶠ _i in L.U.toFilter, True from .of_forall fun _ => trivial).exists
  have e : (ds a).f x l = (v' a l).1 := congrFun (congrFun hx a) l
  have val : ((ns a).f z l).val =
      affine (m l) ((ds a).L l) ((ds a).f x l, (v' a l).2) :=
    funext fun j => (ex a).2.2 i z l j
  rw [e] at val
  exact val.trans (hv a l)

theorem preserve (L : ScaledModel v 0)
    (ex : ∀ a, Expanded m a ((ds a).data L) (with_digits m (ns a) L))
    (h : Independent ds) : Independent ns := by
  refine ⟨⟨?_,onto L ex h⟩,?_⟩
  · intro x z eq
    have pair := fun a l => unpair L ex a l x z (congrFun (congrFun eq a) l)
    exact Prod.ext (h.1.1 (funext fun a => funext fun l => (pair a l).1))
      (funext fun a => funext fun l => (pair a l).2)
  · intro I x z eq
    have pair := fun a l hl => unpair L ex a l x z (eq a l hl)
    exact ⟨h.2 I x.1 z.1 (fun a l hl => (pair a l hl).1),
      fun a l hl => (pair a l hl).2⟩

end
end Erdos366.PacketCosts
