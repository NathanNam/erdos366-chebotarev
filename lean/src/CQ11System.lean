import CQ11Base
namespace Erdos366.BillIdentity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {D : Env Y}

/-- Numerical cost relative to a prescribed pure tap background.
The final subtraction is a real offset, for instance the marker capacity. -/
def netCost (b : TestPrice E) (B t : Test E A) (c U : ℝ) :=
  (b.cost (B + t) - b.cost B - c) / U

omit [NumberField E] in
theorem net_aff (B t : Test E A) (c U : ℝ) :
    TestPrice.Aff (fun b => netCost b B t c U) :=
  (((TestPrice.Aff.cost (B+t)).sub (.cost B)).sub (.const c)).div_const U

/-- Apply the existing upstream one-band pricing system, with its own
multiplexed fee. No fee on the background or on the enlarged side. -/
theorem cold_transfer (S : WindowPrice.System E) (hκ : 0 < κ)
    {B t : Test E A} {B' t' : Test E D}
    (b : B.Taps) (b' : B'.Taps) (ht : t.Pure) (ht' : t'.Pure)
    {c d U e : ℝ} (hu : 0 < U)
    (warm : ∀ L : ScaledModel v κ,
      netCost L.testPrice B t c U ≤ netCost L.testPrice B' t' d U + e) :
    netCost S.C B t c U ≤ netCost S.C B' t' d U + e +
      κ * (t.fee / v.place.weight) / U := by
  have hp : (B + t).Pure := (Test.all_add _ _ _).mpr ⟨b.pure,ht⟩
  have hp' : (B' + t').Pure := (Test.all_add _ _ _).mpr ⟨b'.pure,ht'⟩
  have left := S.pf_single v hκ hp
  rw [map_add, b.fee, zero_add] at left
  have right := S.dom v hκ hp'
  have mid := (S.W_transfer v hκ).le (net_aff B t c U)
    ((net_aff B' t' d U).add (.const e)) warm
  unfold netCost at mid ⊢
  rw [S.taps v hκ b, S.taps v hκ b'] at mid
  have l : (S.C.cost (B+t) - S.C.cost B - c) / U ≤
      ((S.W v κ).cost (B+t) - S.C.cost B - c) / U + κ * (t.fee / v.place.weight) / U := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [left]) hu.le
  have r := div_le_div_of_nonneg_right
    (sub_le_sub_right (sub_le_sub_right right (S.C.cost B')) d) hu.le
  exact l.trans (add_le_add_left (mid.trans (add_le_add_left r e)) _)

end
end Erdos366.BillIdentity
