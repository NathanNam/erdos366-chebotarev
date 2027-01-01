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
variable {E : Type} [Field E] [NumberField E] {v₀ : FinPlace E} {κ : ℝ}

theorem shadow_match (L : ScaledModel v₀ κ)
    (a : Layout I S H F r x t p v)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    {G : L.ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {φ : ∀ i, Vec ι →+ G i}
    {h : ℝ} (ha : 0 ≤ h) (hh : h * 3^depth t ≤ 3*(1*H)) (hf : Compatible F φ m) :
    Matches (actual L B (fun P => p.body (tap P 0 id) 1))
      I m (Erdos366.TapPrice.inputs φ x (fun _ => p.back)) t h (fun i => φ i ∘ v) := by
  intro D _ _ Ξ l e w z
  have floor := ((tree_account a ht hx).2 (start_floor A) (fun _ => holds_tap)).2
  have upper : (actual L B (fun P => p.body (tap P 0 id) 1)).Assigns
      (fun _ => B) (fun _ => id) :=
    (Ctx.assigns_base L.series (fun _ => B)).ext (Ctx.more_ext _ _)
  have body : HasBody Ξ l (fun i => p.body (tap (L.series.lab i) 0 id) 1) := by
    filter_upwards [e.more] with i hi
    obtain ⟨c,hc⟩ := hi
    rw [hc,actual_body L B floor i]
    exact ⟨c,rfl⟩
  have hi : AtZero Ξ (fun i => p.back ∘ l i) :=
    (upper.ext e).2.map (fun _ => p.back)
  have obs := ((visible a Ξ l 1 (fun i => tap (L.series.lab i) 0 id)
    (upper.ext e).1 body).2 hi).2
  have cover := observed_covers ht hx (valid a hS hH ht hx).2.2 zero_le_one obs φ m hf
  refine apply_cover cover ?_ (z.2 Ξ.ext_refl) ha hh
  intro n
  exact .of_forall fun _ => rfl

variable {R : Type} [Ring R] {u : Tree β Unit}

/-- The output in the mixed bill is a single shadow for all finite
ring images, all subsequent extensions and all allowed test heights. -/
theorem tree_shadow (L : ScaledModel v₀ κ) (f : Vec ι ≃+ R)
    (a : Layout I S H (fun _ => coordinates f) r x u p v)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I u) (hx : Inputs A x a₀ u)
    {b : ℝ} (hb : b * 3^depth u ≤ 3*H) :
    Shadow (actual L B (fun P => p.body (tap P 0 id) 1))
      I (fun n _ => f ∘ x n ∘ p.back) u b (fun _ => f ∘ v) := by
  have upper : (actual L B (fun P => p.body (tap P 0 id) 1)).Assigns
      (fun _ => B) (fun _ => id) :=
    (Ctx.assigns_base L.series (fun _ => B)).ext (Ctx.more_ext _ _)
  refine ⟨Set.range (f ∘ v),Set.finite_range _,?_,upper.2.map (fun _ => f ∘ v),
    fun _ w => ⟨w,rfl⟩,?_⟩
  · exact .of_forall fun _ => (tree_account a ht hx).1.post f
  intro G _ _ φ h₀ ha hz
  have hh : h₀ * 3^depth u ≤ 3 * (1 * H) := by
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right hz (by positivity)).trans hb
  intro D _ _ Ω l e w sw
  exact shadow_match L a hS hH ht hx ha hh (ring_rule f φ) e w sw

end
end Erdos366.TwoCuts
