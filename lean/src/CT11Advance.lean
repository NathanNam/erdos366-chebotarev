import CS11Install
namespace Erdos366.PacketFamily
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

variable {X Y ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H S : ℝ} {p : Path A B}
    {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}
variable {E : Type} [Field E] [NumberField E] {v₀ : FinPlace E} {κ : ℝ}
    {R : Type} [Ring R] {u : Tree β Unit} {b : Family X} {e : ℝ}

/-- A floor on the whole assignment propagates through the layout,
regardless of the price of the previous packets. -/
theorem pass_floor (a : Layout I S H F r x t p v) (hb : HasFloor b) :
    HasFloor (fun P => p.body (b P) 1) := by
  induction a with
  | leaf => exact hb
  | @node X Y Z _ _ _ _ _ _ A B C x l k J m g a p q v w r t _ _ _ _ il ik =>
    exact fun P => pair_floor (ik (il hb) P) g (raw q (F m) v w) H

/-- On the enlarged space the previous packets are an additional
summand pulled back along the same projection. -/
theorem more_body (a : Layout I S H F r x t p v) (hb : HasFloor b) (P : PriceModel) :
    p.body (b P) 1 = p.body (tap P 0 id) 1 + (b P).comap p.back := by
  have c := (self_square a).bodies (tap P 0 id) (b P) 1
  rw [Body.comap_id,Body.comap_id, add_comm (tap P 0 id), (hb P).eq] at c
  exact c

theorem over_floor (a : Layout I S H F r x t p v) (hb : HasFloor b)
    (L : ScaledModel v₀ κ) :
    (actual L B (fun P => p.body (tap P 0 id) 1)).Ext
      (actual L B (fun P => p.body (b P) 1)) (fun _ => id) := by
  have eq : (actual L B (fun P => p.body (tap P 0 id) 1)).more
      (fun i => (b (L.series.lab i)).comap p.back) =
      actual L B (fun P => p.body (b P) 1) := by
    unfold actual
    rw [Ctx.more_more]
    congr 1
    funext i
    exact (more_body a hb _).symm
  rw [← eq]
  exact Ctx.more_ext _ _

theorem next_shadow (L : ScaledModel v₀ κ) (f : Vec ι ≃+ R)
    (a : Layout I S H (fun _ => coordinates f) r x u p v)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I u) (hx : Inputs A x a₀ u)
    (hb : HasFloor b) {h : ℝ} (lim : h * 3^depth u ≤ 3*H) :
    Shadow (actual L B (fun P => p.body (b P) 1))
      I (fun n _ => f ∘ x n ∘ p.back) u h (fun _ => f ∘ v) :=
  keep_shadow (tree_shadow L f a hS hH ht hx lim) (over_floor a hb L)

end
end Erdos366.PacketFamily
