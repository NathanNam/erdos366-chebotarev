import CR11Background
import CR11Change
namespace Erdos366.FixedTaps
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
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
open Erdos366.MixedGate
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Evidence about a realization. The index w is computed by the real
mixed recursion. There is no comparison between w and a test price in
the constructor. The budget is for the whole change of context. -/
inductive Tracked (L : ScaledModel v κ) (B : Test E A) :
    Test E A → List (Mark E A) → ℝ → ℝ → Prop where
  | intro {Λ : Type} {Y : Λ → Type} {I : Λ → Sector} {f : ∀ w, X → Y w}
      {Z : Type} [AddCommGroup Z] {V : Λ → Type} [∀ w, AddCommGroup (V w)]
      {Q : L.ι → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
      {Γ : Ctx L.series Q} {j : ∀ i, Q i → X × (Internal.Read.rep (B.read L)).P.Y i}
      {a : Asymptotic L.U} {b : ℝ}
      (path : Chain (baseAfter L B) Γ j a) (bound : a ≤ Asymptotic.const L.U b)
      (codes : ∀ w, Table E A (I w) (f w)) (g : ∀ w, Z →+ V w)
      (d : Λ → ℝ) (l : List Λ) (y : ∀ i, Q i → Z)
      (same : SameOn L f l (fun i => Prod.fst ∘ j i) g y) (m : List (Mark E A)) :
      Tracked L B (tapList codes d l) m b
        (Asymptotic.st (mixed L Γ g d l y (askAt L m (fun i => Prod.fst ∘ j i))))

/-- Errors do not accumulate over the individual taps or marker tickets. -/
theorem tracked_bound {L : ScaledModel v κ} {B O : Test E A}
    {m : List (Mark E A)} {b w : ℝ} (h : Tracked L B O m b w) :
    |w - labBill L B O m| ≤ b := by
  cases h with
  | @intro Λ Y I f Z _ V _ Q _ _ Γ j a b path bound codes g d l y same m =>
    have hj := (base_assign L B).ext path.extension
    have e := chain_st path bound ((tapList codes d l + tests m).read L) (fun _ => Prod.fst)
    rw [base_eval, map_sub] at e
    rw [mixed_eval L Γ (fun i => Prod.fst ∘ j i) hj codes g d l y same m, lab_identity]
    exact e

/-- Tap-only status of the fixed output is a consequence of the
construction for even one witness. -/
theorem tracked_taps {L : ScaledModel v κ} {B O : Test E A}
    {m : List (Mark E A)} {b w : ℝ} (h : Tracked L B O m b w) : O.Taps := by
  cases h with
  | intro _ _ codes _ d l _ _ _ => exact taps_list codes d l

end
end Erdos366.FixedTaps
