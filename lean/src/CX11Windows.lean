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

/-- Single coordinate of a literal marker. Take its value from the
projected assignment, apply the specified automorphism and use a closed
band at the enlarged endpoints. No abstract test is an input. -/
def oneWindow (L : ScaledModel v 0)
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (j : Y → X)
    (c : β → ℝ) (ε : ℝ) (a : K) (r : Entry β E) (i : Fin (batch G)) :
    Request L.series (fun _ => Y) :=
  ⟨L.R, Erdos366.FreshGate.raw (L.win (tag r.leaf) .id 0
    (rise 0 r.height (Set.Icc (c r.leaf * r.lo * Real.exp (-ε))
      (c r.leaf * r.hi * Real.exp ε)))),
    fun u w => L.glob u (RingOfIntegers.mapRingHom r.aut.toRingHom
      (((ds a).f (j w) r.leaf).val i))⟩

def windows (L : ScaledModel v 0)
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (j : Y → X)
    (c : β → ℝ) (ε : ℝ) (R : K → List (Entry β E)) (order : List K) :=
  order.flatMap fun a => (R a).flatMap fun r =>
    (List.finRange (batch G)).map (oneWindow L ds j c ε a r)

/-- The equality is literal, including the order of all coordinates. -/
theorem windows_plan (L : ScaledModel v 0)
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (hj : B.Local A j)
    (pos : ∀ l, 0 < c l) (width : Widths G R [] c ε) (order : List K) :
    windows L ds j c ε R order =
      askAt L ((Erdos366.TwoCuts.plan ds hj pos width).marks order) (fun _ => id) := by
  induction order with
  | nil => rfl
  | cons a order ih =>
    unfold windows askAt Plan.marks at *
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,← ih]
    congr 1
    let f := fun z : Entry β E × Fin (batch G) => oneWindow L ds j c ε a z.1 z.2
    have e : ((R a).flatMap fun r =>
        (List.finRange (batch G)).map (oneWindow L ds j c ε a r)) =
        (expand (batch G) (R a ++ [])).map f := by
      simp only [expand, List.append_nil, List.map_flatMap, List.map_map]
      rfl
    rw [e, ← List.attach_map_val (l := expand (batch G) (R a ++ []))]
    simp only [List.map_map]
    rfl

theorem windows_schedule [Finite X] [Nonempty X] (L : ScaledModel v 0)
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (hj : B.Local A j)
    (pos : ∀ l, 0 < c l) (width : Widths G R [] c ε) (order : List K) :
    windows L ds j c ε R order =
      (schedule L (fun a => (ds a).data L) c ε R [] order).map
        (Erdos366.ReadingGate.along (fun _ => j)) :=
  (windows_plan L ds hj pos width order).trans (fixed_schedule ds hj pos width L order).symm

end
end Erdos366.SourceCost
