import CR11Base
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
open Erdos366.DigitPrice Erdos366.BillGate Erdos366.BatchGate
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {D : Env Y} {β K : Type} [Fintype β] [Fintype K]

/-- A common additive discrepancy cancels. Only one inequality on
the difference is needed, and the allowance is paid once. -/
theorem one_sided {a a' w w' c c' U e ρ : ℝ} (h : 0 < U)
    (h₁ : (a-c)/U ≤ (a'-c')/U + e)
    (h₂ : w-w' ≤ a-a'+U*ρ) :
    (w-c)/U ≤ (w'-c')/U + (e+ρ) := by
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ h] at h₁ ⊢
  linarith only [h₁,h₂]

/-- The fixed tests are chosen before the laboratories. The actual
pair is allowed to vary with the laboratory, including its upper bound. -/
theorem approx_cold (S : WindowPrice.System E)
    {tag : β → Sector} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    {c : β → ℝ} {G n : ℕ} {M ε C B η ω ρ : ℝ}
    {b o : Test E A} {b' o' : Test E D} {l : List (Mark E A)} {l' : List (Mark E D)}
    (hκ : 0 < κ) (hb : b.Taps) (ho : o.Taps) (hb' : b'.Taps) (ho' : o'.Taps)
    (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hB : 0 ≤ B)
    (pos : 0 < (Fintype.card K:ℝ) * batch G * ω)
    (pairs : ∀ L : ScaledModel v κ, ∃ a a' H,
      Paired tag R₀ R c G n M κ ε C B η ω a a' H ∧
      labBill L b o l - labBill L b' o' l' ≤
        a - a' + ((Fintype.card K:ℝ) * batch G * ω) * ρ) :
    netCost S.C b (o + tests l) (∑ i, capacity (batch G) tag ε (R₀ i))
      ((Fintype.card K:ℝ) * batch G * ω) ≤
    netCost S.C b' (o' + tests l') (∑ i, capacity (batch G) tag ε (R₀ i ++ R))
      ((Fintype.card K:ℝ) * batch G * ω) + (loss G n C B η ε + ρ) +
    κ * ((o + tests l).fee / v.place.weight) / ((Fintype.card K:ℝ) * batch G * ω) := by
  apply cold_transfer S hκ hb hb'
    ((Test.all_add _ _ _).mpr ⟨ho.pure, tests_pure l⟩)
    ((Test.all_add _ _ _).mpr ⟨ho'.pure, tests_pure l'⟩) pos
  intro L
  obtain ⟨a,a',H,h,cmp⟩ := pairs L
  have w := (pointwise h he hn hw hB pos).2.2.2
  rw [lab_identity,lab_identity] at cmp
  exact one_sided pos w cmp

end
end Erdos366.FixedTaps
