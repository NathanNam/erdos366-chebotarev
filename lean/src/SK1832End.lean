import SK1830End
import CW11Product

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
open Erdos366.DigitLifts
open Erdos366.BatchGate (Split)
open Erdos366.PacketFamily Erdos366.PacketCosts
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
    {m : β → Section1817 E}
    {ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m))}

theorem install1832 (m : β → Section1817 E) (a : K)
    (d : Erdos366.TwoCuts.Leaves E G tag A) :
    ∃ d' : Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m)),
    ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ),
      Enlarged1821 m a (d.data L) (with_digits1830 m d' L) := by
  let F := fun l => Set.range (combine1817 (m l) (d.L l))
  let e := fun l => Set.rangeFactorization (combine1817 (m l) (d.L l))
  let fo := d.fin
  let no := d.ne
  let fl : ∀ l, Fintype ↥(F l) := fun l => by unfold F; exact Fintype.ofFinite _
  let nl : ∀ l, Nonempty ↥(F l) := fun l => Nonempty.map (e l) inferInstance
  choose h ha hl using fun l => alphabet_bound (F l)
  let f := fun (w : X × Erdos366.DigitPrice.Box K (batch G) (fun l => (m l).A)) l =>
    e l (d.f w.1 l,w.2 a l)
  have loc : (A.prod (digits1830 K G tag m)).Local
      (Erdos366.RawPacket.background (fun l => ↥(F l)) tag) f := by
    intro J w z rel l hj
    exact congrArg (e l) (Prod.ext (d.loc rel.1 l hj) (rel.2 a l hj))
  refine ⟨⟨d.M,F,h,d.hm,ha,hl,f,loc⟩,?_⟩
  intro v κ L
  exact ⟨rfl,fun _ => rfl,fun _ _ _ _ => rfl⟩

theorem recover_pair1832 (L : ScaledModel v 0)
    (ex : ∀ a, Enlarged1821 m a ((ds a).data L) (with_digits1830 m (ns a) L))
    (inj : ∀ a l, Function.Injective (combine1817 (m l) ((ds a).L l)))
    (a : K) (l : β)
    (x z : X × Erdos366.DigitPrice.Box K (batch G) (fun k => (m k).A))
    (eq : (ns a).f x l = (ns a).f z l) :
    (ds a).f x.1 l = (ds a).f z.1 l ∧ x.2 a l = z.2 a l := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _i in L.U.toFilter, True from .of_forall fun _ => trivial).exists
  have val : ∀ w, ((ns a).f w l).val =
      combine1817 (m l) ((ds a).L l) ((ds a).f w.1 l, w.2 a l) :=
    fun w => funext fun j => (ex a).2.2 i w l j
  have h := inj a l
    ((val x).symm.trans ((congrArg Subtype.val eq).trans (val z)))
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem all_tuples1832 (L : ScaledModel v 0)
    (ex : ∀ a, Enlarged1821 m a ((ds a).data L) (with_digits1830 m (ns a) L))
    (h : Independent ds) : Function.Surjective (assignment ns) := by
  intro w
  have hit : ∀ a l, ∃ v : ↥((ds a).L l) × (Fin (batch G) → (m l).A),
      combine1817 (m l) ((ds a).L l) v = (w a l).val := by
    intro a l
    have e : (ns a).L l = Set.range (combine1817 (m l) ((ds a).L l)) := (ex a).2.1 l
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
      combine1817 (m l) ((ds a).L l) ((ds a).f x l, (v' a l).2) :=
    funext fun j => (ex a).2.2 i z l j
  rw [e] at val
  exact val.trans (hv a l)

theorem preserve_product1832 (L : ScaledModel v 0)
    (ex : ∀ a, Enlarged1821 m a ((ds a).data L) (with_digits1830 m (ns a) L))
    (inj : ∀ a l, Function.Injective (combine1817 (m l) ((ds a).L l)))
    (h : Independent ds) : Independent ns := by
  refine ⟨⟨?_,all_tuples1832 L ex h⟩,?_⟩
  · intro x z eq
    have pair := fun a l => recover_pair1832 L ex inj a l x z (congrFun (congrFun eq a) l)
    exact Prod.ext (h.1.1 (funext fun a => funext fun l => (pair a l).1))
      (funext fun a => funext fun l => (pair a l).2)
  · intro I x z eq
    have pair := fun a l hl => recover_pair1832 L ex inj a l x z (eq a l hl)
    exact ⟨h.2 I x.1 z.1 (fun a l hl => (pair a l hl).1),
      fun a l hl => (pair a l hl).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.install1832
#print axioms Erdos366.Skeleton.Neutral.recover_pair1832
#print axioms Erdos366.Skeleton.Neutral.all_tuples1832
#print axioms Erdos366.Skeleton.Neutral.preserve_product1832
