import CT11Advance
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

omit [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem floors_absorbed (hb : HasFloor b) (P : PriceModel)
    (x : β → X → Vec ι) (t : Tree β δ) :
    b P + floors P x t = b P := by
  induction t with
  | leaf J n => exact (floor_map (hb P) (x n)).eq
  | node _ _ _ _ il ik => rw [floors,← add_assoc,il,ik]

theorem actual_id (L : ScaledModel v₀ κ) (A : Env X) :
    actual L A (fun P => tap P 0 id) = Ctx.base L.series (fun _ => A) := by
  apply Ctx.ext
  · rfl
  funext i
  exact actual_body L A (b := fun P => tap P 0 id) (fun _ => holds_tap) i

/-- The next packet launches on an existing body. Its replay still
uses just the width of the new tree, regardless of the old readings. -/
theorem next_replay (L : ScaledModel v₀ κ) (f : Vec ι ≃+ R)
    (a : Layout I S H (fun _ => coordinates f) r x u p v)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I u) (hx : Inputs A x a₀ u)
    (hb : HasFloor b) :
    Replay (actual L A b) (actual L B (fun P => p.body (b P) 1))
      (fun _ => p.back) (Erdos366.BaseChange.error L.U ι u (fun _ => 1) H S) := by
  let k : Copy A Y := ⟨Y,B,p,id⟩
  have original : (actual L A b).Assigns (fun _ => A) (fun _ => id) :=
    (Ctx.assigns_base L.series (fun _ => A)).ext (Ctx.more_ext _ _)
  refine copy_again f a ht hx hS hH original.1 original.2 zero_le_one
    (k := fun _ => k) (Δ := actual L B (fun P => p.body (b P) 1)) ?_ ?_
  · exact .of_forall fun _ => ⟨self_square a,a⟩
  · refine ⟨rfl,?_⟩
    funext i
    rw [actual_body L B (pass_floor a hb) i,actual_body L A hb i]
    change p.body (b (L.series.lab i)) 1 =
      p.body (b (L.series.lab i) + floors (L.series.lab i) x u) 1
    rw [floors_absorbed hb]

end
end Erdos366.PacketFamily
