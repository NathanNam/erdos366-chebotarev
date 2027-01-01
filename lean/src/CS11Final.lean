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
variable (E : Type) [Field E] [NumberField E]
section Pair
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm
variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I U J K : Sector} {H S Y : ℝ} {x : X → Vec ι}
variable {p : Erdos366.CascadeGate.Plan}

/-- Both discarded taps are restored on the actual enlarged space.
The retained output may be observed any number of times. -/
theorem pair_bill (tx : A.Typed I x) (hp : Erdos366.CascadeGate.Ready p I J Y S H) :
    Prices E (env p A J ι) (fun L => attachPair p (tap L 0 id) x H 1)
      J Erdos366.Nested.output (2 * toll (Fintype.card ι) H S) := by
  have h := pair_account (start_floor A) tx hp
  rw [zero_add] at h
  exact h.prices E (output_type A p.mid p.drop₁ J p.drop₂ ι p.r p.q)

end Pair
section Tree
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
variable {X Y ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H S : ℝ} {p : Path A B}
    {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}

theorem tree_bill {R : Type} [AddCommGroup R] (f : Vec ι →+ R)
    (h : Layout I S H F r x t p v) (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    Prices E B (fun L => p.body (tap L 0 id) 1) (rootSector t) (f ∘ v)
      (expense ι t H S) := by
  obtain ⟨ty,q⟩ := tree_account h ht hx
  have a := (q (start_floor A) (fun _ => holds_tap)).1
  rw [zero_add] at a
  exact a.prices E (ty.post f)

omit [DecidableEq ι] in
theorem tree_bound {D e G : ℕ} {a : ℝ} (he : 0 < e) (h : Erdos366.ShadowGate.Ready D e G a)
    (hd : depth t ≤ D) (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e) :
    expense ι t (cap t G) (slack G) ≤
      batch G * (rootSector t).mass * (G:ℝ)^(-a) / 4 := by
  rw [expense_width]
  have hw := Erdos366.ShadowGate.pointwise he h hd hj hk (s := 1) zero_le_one
  rw [one_mul] at hw
  exact div_le_div_of_nonneg_right hw (by norm_num)
end Tree

end
end Erdos366.TwoCuts
