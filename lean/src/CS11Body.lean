import CR11Final
namespace Erdos366.TwoCuts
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
open Erdos366.BillIdentity WindowPrice
open Erdos366.MixedGate
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
open Erdos366.BillIdentity Erdos366.FixedTaps WindowPrice
variable {W : Type} [Finite W] [Nonempty W] {A : Env W}

/-- The background can be evaluated by its actual bodies instead of
its representative with auxiliary variables. -/
theorem body_background {L : ScaledModel v κ} {B : Test E A}
    {z : ∀ i, Body (L.series.lab i) W} (hz : (B.read L).Realizes z)
    (H : Test E A) :
    ((Ctx.base L.series (fun _ => A)).more z).eval (H.read L) (fun _ => id) =
      ((B+H).read L).cost - (B.read L).cost := by
  have h := hz.eval_sup (Ctx.assigns_base L.series (fun _ => A)) (H.read L)
  simp only [Body.comap_id] at h
  rw [Test.read_add]
  exact eq_sub_of_add_eq' h.symm

/-- A bounded path now starts on the scalar-body context itself. -/
theorem body_bill {L : ScaledModel v κ} {B O : Test E A}
    {z : ∀ i, Body (L.series.lab i) W} (hz : (B.read L).Realizes z)
    {Q : L.ι → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx L.series Q} {j : ∀ i, Q i → W}
    {a : Asymptotic L.U} {b : ℝ}
    (path : Chain ((Ctx.base L.series (fun _ => A)).more z) Δ j a)
    (budget : a ≤ Asymptotic.const L.U b) (m : List (Mark E A)) :
    |Asymptotic.st (Δ.eval ((O + tests m).read L) j) - labBill L B O m| ≤ b := by
  have h := chain_st path budget ((O + tests m).read L) (fun _ => id)
  rw [body_background hz,map_sub] at h
  rw [lab_identity]
  exact h



variable {Λ : Type} {Y : Λ → Type} {I : Λ → Sector} {f : ∀ w, W → Y w}

theorem body_realizes (L : ScaledModel v κ)
    (c : ∀ w, Table E A (I w) (f w)) (d : Λ → ℝ) (l : List Λ) :
    ((tapList c d l).read L).Realizes
      (fun i => (l.map fun w => Body.tap (L.series.lab i) (up (d w)) (f w)).sum) := by
  induction l with
  | nil =>
    rw [tapList,List.map_nil,List.sum_nil,Test.read_zero]
    exact Internal.Read.realizes_bot
  | cons w l ih =>
    have hw : tapList c d (w::l) = (c w).test (d w) + tapList c d l := rfl
    rw [hw,Test.read_add]
    exact ((c w).realizes L (d w)).sup ih

/-- A path on the full assignment space may add tilted taps on its
fresh variables. The actual output can depend on all those variables. -/
theorem body_mixed {L : ScaledModel v κ} {B : Test E A}
    {z : ∀ i, Body (L.series.lab i) W} (hz : (B.read L).Realizes z)
    {Q : L.ι → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx L.series Q} {j : ∀ i, Q i → W}
    {a : Asymptotic L.U} {b : ℝ}
    (path : Chain ((Ctx.base L.series (fun _ => A)).more z) Δ j a)
    (budget : a ≤ Asymptotic.const L.U b)
    {Z : Type} [AddCommGroup Z] {V : Λ → Type} [∀ w, AddCommGroup (V w)]
    (c : ∀ w, Table E A (I w) (f w)) (g : ∀ w, Z →+ V w)
    (d : Λ → ℝ) (l : List Λ) (y : ∀ i, Q i → Z)
    (same : SameOn L f l j g y) (m : List (Mark E A)) :
    |Asymptotic.st (mixed L Δ g d l y (askAt L m j)) - labBill L B (tapList c d l) m| ≤ b := by
  have hj : Δ.Assigns (fun _ => A) j :=
    ((Ctx.assigns_base L.series (fun _ => A)).ext (Ctx.more_ext _ z)).ext path.extension
  rw [mixed_eval L Δ j hj c g d l y same m]
  exact body_bill hz path budget m

end
end Erdos366.TwoCuts
