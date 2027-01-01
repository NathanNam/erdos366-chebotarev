import CS11Price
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
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
variable {X Y ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H S : ℝ} {p : Path A B}
    {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}

/-- The recorded design can replay against itself with both maps
the identity, even at a node whose inputs are dependent. -/
theorem self_square (h : Layout I S H F r x t p v) : Square p p id id := by
  induction h with
  | leaf => exact unit_square (σ := id) (fun _ _ _ h => h)
  | @node X Y Z _ _ _ _ _ _ A B C x l k J m g a p q v w r t _ _ _ _ il ik =>
    exact square_follow (square_follow il ik) (pair_square
      (show C.Local C id from fun _ _ _ h => h) g J (raw q (F m) v w) H)

omit [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem base_floors (P : PriceModel) (x : β → X → Vec ι) (t : Tree β δ) :
    tap P 0 id + floors P x t = tap P 0 id := by
  induction t with
  | leaf J n => exact (floor_map holds_tap (x n)).eq
  | node _ _ _ _ il ik => rw [floors,← add_assoc,il,ik]

variable {E : Type} [Field E] [NumberField E] {v₀ : FinPlace E} {κ : ℝ}
    {R : Type} [Ring R] {u : Tree β Unit}

/-- The actual context of the fixed test is itself a launch, with
the original replay guarantee against all further extensions. -/
theorem tree_replay (L : ScaledModel v₀ κ) (f : Vec ι ≃+ R)
    (a : Layout I S H (fun _ => coordinates f) r x u p v)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I u) (hx : Inputs A x a₀ u) :
    Replay (Ctx.base L.series (fun _ => A)) (actual L B (fun P => p.body (tap P 0 id) 1))
      (fun _ => p.back) (Erdos366.BaseChange.error L.U ι u (fun _ => 1) H S) := by
  let k : Copy A Y := ⟨Y,B,p,id⟩
  have original := Ctx.assigns_base L.series (fun _ => A)
  have floor := ((tree_account a ht hx).2 (start_floor A) (fun _ => holds_tap)).2
  refine copy_again f a ht hx hS hH original.1 original.2 zero_le_one
    (k := fun _ => k) (Δ := actual L B (fun P => p.body (tap P 0 id) 1)) ?_ ?_
  · exact .of_forall fun _ => ⟨self_square a,a⟩
  · refine ⟨rfl,?_⟩
    funext i
    rw [actual_body L B floor i]
    change p.body (tap (L.series.lab i) 0 id) 1 =
      p.body (tap (L.series.lab i) 0 id + floors (L.series.lab i) x u) 1
    rw [base_floors]

end
end Erdos366.TwoCuts
