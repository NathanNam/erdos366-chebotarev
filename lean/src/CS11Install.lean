import CS11Final
import CS11Replay
import CS11Schedule
import CS11Shadow
namespace Erdos366.TwoCuts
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
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
open Erdos366.BillIdentity
open Erdos366.Carry Erdos366.CascadeGate Erdos366.QuotientTerm
variable {X ι β : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I : Sector} {H S : ℝ} {x : β → X → Vec ι}
    {t : Tree β Unit} {a₀ : β → ℝ} {R : Type} [Ring R]

/-- The same finite space, projection, body and output, chosen before
the place and laboratory, meet all three guarantees. The input is the
base context on X. No pre-existing shadow or price match is assumed. -/
theorem made (E : Type) [Field E] [NumberField E] (f : Vec ι ≃+ R)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (p : Path A B)
      (v : Y → Vec ι) (r : Design),
      Layout I S H (fun _ => coordinates f) r x t p v ∧
      (∀ y, Bound (sizeCost S (fun _ => coordinates f) a₀ t) (v y)) ∧
      Prices E B (fun P => p.body (tap P 0 id) 1) (rootSector t) (f ∘ v)
        (expense ι t H S) ∧
      ∀ {v₀ : FinPlace E} {κ : ℝ} (L : ScaledModel v₀ κ),
        Replay (Ctx.base L.series (fun _ => A)) (actual L B (fun P => p.body (tap P 0 id) 1))
          (fun _ => p.back) (Erdos366.BaseChange.error L.U ι t (fun _ => 1) H S) ∧
        ∀ b : ℝ, b * 3^depth t ≤ 3*H →
          Shadow (actual L B (fun P => p.body (tap P 0 id) 1))
            I (fun n _ => f ∘ x n ∘ p.back) t b (fun _ => f ∘ v) := by
  obtain ⟨Y,fy,ny,B,p,v,form,_,size,_,_⟩ :=
    Erdos366.QuotientTerm.construct (fun _ => coordinates f) hS hH ht hx
  obtain ⟨r,a⟩ := Erdos366.BaseChange.mark form
  refine ⟨Y,fy,ny,B,p,v,r,a,size,tree_bill E f.toAddMonoidHom a ht hx,?_⟩
  intro v₀ κ L
  exact ⟨tree_replay L f a hS hH ht hx, fun _ hb => tree_shadow L f a hS hH ht hx hb⟩

end
end Erdos366.TwoCuts
